"""Reproducible binary64 diagnostics only, never a proof primitive.
Ordinary IEEE operations in a fixed order. No BLAS, transitive FMA,
system transcendental functions or platform-specific quadrature solver.
"""
import numpy as np
from numba import njit
from functools import lru_cache
import math
from fractions import Fraction as Q
from flint import arb,ctx
if not __debug__:raise RuntimeError('Assertions required')
def unique64(ball):
    def rnd(x):
        m,e=map(int,x.man_exp())
        return float(Q(m)*Q(2)**e)
    a,b=rnd(ball.lower()),rnd(ball.upper())
    if a!=b: raise ArithmeticError('quadrature conversion is not unique')
    return a
@lru_cache(maxsize=384)
def nodes(n):
    old=ctx.prec
    try:
        ctx.prec=180
        pairs=[arb.legendre_p_root(int(n),k,weight=True) for k in range(n)]
        xy=sorted((unique64(u),unique64(v)) for u,v in pairs)
        x,y=np.array(xy,dtype=np.float64).T.copy()
        assert len(x)==n and (np.diff(x)>0).all() and (y>0).all()
        assert (np.abs(x)<1).all() and np.array_equal(x,-x[::-1]) and np.array_equal(y,y[::-1])
        x.flags.writeable=False;y.flags.writeable=False
        return x,y
    finally:ctx.prec=old
class RepeatableRandom:
    def __init__(self,seed):
        self.rng=np.random.Generator(np.random.PCG64(seed))
    def uniform(self,lo,hi,size):
        # Same PCG64 draws. Two explicit rounded operations.
        values=self.rng.random(size)
        return np.add(lo,np.multiply(hi-lo,values))
@njit(fastmath=False,cache=False)
def dot(a,b):
    assert a.ndim==1 and b.ndim==1 and len(a)==len(b)
    v=0.
    for i in range(len(a)):v=v+a[i]*b[i]
    return v
@njit(fastmath=False,cache=False)
def mm(a,b):
    m,n=a.shape; r,k=b.shape
    assert n==r
    out=np.zeros((m,k))
    for i in range(m):
        for j in range(n):
            for l in range(k):
                out[i,l]=out[i,l]+a[i,j]*b[j,l]
    return out
@njit(fastmath=False,cache=False)
def systems(A,B):
    # Partial pivoting, ties go to the first row. No fast-math or parallel reductions.
    a=A.copy(); b=B.copy(); n=len(a); k=b.shape[1]
    assert n==a.shape[1] and n==len(b)
    for j in range(n):
        best=j
        for i in range(j+1,n):
            if abs(a[i,j])>abs(a[best,j]):best=i
        assert abs(a[best,j])>0.
        if best!=j:
            for t in range(j,n):a[j,t],a[best,t]=a[best,t],a[j,t]
            for t in range(k):b[j,t],b[best,t]=b[best,t],b[j,t]
        for i in range(j+1,n):
            f=a[i,j]/a[j,j]
            for t in range(j+1,n):a[i,t]=a[i,t]-f*a[j,t]
            for t in range(k):b[i,t]=b[i,t]-f*b[j,t]
    for j in range(n-1,-1,-1):
        for t in range(k):
            out=b[j,t]
            for i in range(j+1,n):out=out-a[j,i]*b[i,t]
            b[j,t]=out/a[j,j]
    return b
def solve(A,b):return systems(A,b[:,None])[:,0]
def inverse(A):return systems(A,np.eye(len(A)))
@njit(fastmath=False,cache=False)
def tensor(C,h):
    n=len(h)
    assert C.shape==(n,n,n)
    first=np.zeros((n,n));second=np.zeros((n,n));corr=np.zeros(n)
    for k in range(n):
        for i in range(n):
            a=0.
            for j in range(n):
                b=C[k,i,j]
                a=a+b*h[j];second[k,j]=second[k,j]+b*h[i]
            first[k,i]=a
            corr[k]=corr[k]+a*h[i]
    return first,second,corr
_S=tuple((-1.)**i/math.factorial(2*i+1) for i in range(11))
_C=tuple((-1.)**i/math.factorial(2*i) for i in range(11))
_E=tuple(1./math.factorial(i) for i in range(20))
@njit(fastmath=False,cache=False)
def sc(x):
    # Cody-Waite reduction with the leading 33 bits of pi/2.
    assert -65536.<=x<=65536.
    n=int(round(x*0.63661977236758134308))
    r=(x-n*1.57079632673412561417)-n*6.07710050650619224932e-11
    r2=r*r; a=_S[10];b=_C[10]
    for i in range(9,-1,-1):
        a=_S[i]+r2*a;b=_C[i]+r2*b
    a*=r
    if n%4==0:return a,b
    if n%4==1:return b,-a
    if n%4==2:return -a,-b
    return -b,a
@njit(fastmath=False,cache=False)
def exp_scalar(x):
    assert -2048.<=x<=128.
    n=int(round(x*1.44269504088896340736))
    r=(x-n*6.93147180369123816490e-1)-n*1.90821492927058770002e-10
    v=_E[19]
    for i in range(18,-1,-1):v=_E[i]+r*v
    return math.ldexp(v,n)
@njit(fastmath=False,cache=False)
def unary(x,kind):
    out=np.empty(len(x))
    for i in range(len(x)):
        if kind==2:out[i]=exp_scalar(x[i])
        else:out[i]=sc(x[i])[kind]
    return out
def sin(x):return unary(x,0)
def cos(x):return unary(x,1)
def exp(x):return unary(x,2)
def atan(x):
    old=ctx.prec
    try:
        ctx.prec=180
        return np.array([unique64(arb(float(a)).atan()) for a in x])
    finally:ctx.prec=old
@njit(fastmath=False,cache=False)
def modal(x,c,z,der):
    out=np.zeros(len(x))
    for j in range(len(z)):
        p=z[j].real; q=z[j].imag; a=c[j].real; b=c[j].imag
        for k in range(der):a,b=a*p-b*q,a*q+b*p
        for i in range(len(x)):
            v=x[i]; s,t=sc(v*q)
            out[i]=out[i]+exp_scalar(v*p)*(t*a-s*b)
    return 2*out
@njit(fastmath=False,cache=False)
def transform(t,x,w1,w2,a):
    n=len(t); out=np.empty(n); den=np.empty(n)
    for i in range(n):
        u=0.;v=0.
        for j in range(len(x)):
            c=sc(t[i]*x[j])[1]
            u=u+c*w1[j];v=v+c*w2[j]
        sinc=sc(t[i])[0]/t[i] if t[i]!=0. else 1.
        den[i]=a*a+2*sinc+2*v
        out[i]=u
    return out,den
@njit(fastmath=False,cache=False)
def amplitude(t,x,g,a):
    out=np.empty(len(t))
    for i in range(len(t)):
        u=0.;v=0.
        for j in range(len(x)):
            s,c=sc(t[i]*x[j])
            u=u+c*g[j]; v=v-s*g[j]
        u=u+a;out[i]=u*u+v*v
    return out

