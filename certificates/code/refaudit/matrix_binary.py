"""Deterministic binary64 kernels for matrix trials in the supplementary suite.

Full symmetric reduction in a fixed order. Only extreme eigenvalue estimates
are requested by the search. No estimate certifies positivity. All the
original independent residual and shifted Cholesky predicates are retained.
"""
import math
from decimal import Decimal,localcontext
from functools import lru_cache
import numpy as np
from numba import njit
if not __debug__: raise RuntimeError("Run with assertions enabled")
@njit(fastmath=False,cache=False)
def tridiagonal(a):
    n=len(a)
    A=np.empty((n,n))
    for k in range(n):
        for j in range(k,n):A[k,j]=a[j,k] # UPLO = lower
    d=np.empty(n);e=np.zeros(n);u=np.empty(n);w=np.empty(n)
    for k in range(n-1):
        d[k]=A[k,k]
        lo=k+1;scale=0.
        for j in range(lo,n):scale=max(scale,abs(A[k,j]))
        if scale==0.:continue
        sq=0.
        for j in range(lo,n):
            u[j]=A[k,j]/scale
            sq+=u[j]*u[j]
        alpha=-math.copysign(math.sqrt(sq),u[lo])
        e[k]=scale*alpha
        l=math.sqrt(2.*(sq-alpha*u[lo]))
        u[lo]-=alpha
        for j in range(lo,n):
            u[j]/=l
            w[j]=0.
        # Apply HAH, H=I-2uu^t, entirely to the upper triangle.
        for i in range(lo,n):
            ui=u[i]
            p=w[i]+A[i,i]*ui
            for j in range(i+1,n):
                t=A[i,j]
                p+=t*u[j]
                w[j]+=t*ui
            w[i]=p
        phi=0.
        for j in range(lo,n):phi+=w[j]*u[j]
        for j in range(lo,n):w[j]=2.*(w[j]-phi*u[j])
        for i in range(lo,n):
            ui=u[i];wi=w[i]
            for j in range(i,n):
                A[i,j]-=ui*w[j]+wi*u[j]
    d[-1]=A[-1,-1]
    return d,e
@njit(fastmath=False,cache=False)
def edge(d,e,rank):
    # Gershgorin enclosure for the tridiagonal search, followed by Sturm counts.
    n=len(d);r=0.
    for j in range(n):
        r=max(r,abs(d[j])+abs(e[j])+(abs(e[j-1]) if j else 0.))
    if r==0.:return 0.
    r*=1.+1.e-12
    a=-r;b=r
    for _ in range(110):
        m=(a+b)*.5
        if m==a or m==b:break
        q=d[0]-m;num=0
        for j in range(n):
            if abs(q)<1.e-240:q=-1.e-240
            if q<0.:num+=1
            if j+1<n:q=d[j+1]-m-e[j]*e[j]/q
        if num<=rank:a=m
        else:b=m
    return (a+b)*.5
def edges(a):
    assert a.dtype==np.float64 and a.shape==(len(a),len(a)) and len(a) and np.isfinite(a).all()
    d,e=tridiagonal(np.ascontiguousarray(a))
    assert np.isfinite(d).all() and np.isfinite(e).all()
    v=edge(d,e,0),edge(d,e,len(d)-1)
    assert v[0]<=v[1] and np.isfinite(v).all()
    return np.float64(v[0]),np.float64(v[1])
@njit(fastmath=False,cache=False)
def factor(a):
    # Cholesky row by row. Column k of L remains contiguous in t[k].
    n=len(a);t=np.zeros((n,n));w=np.empty(n)
    for i in range(n):
        for j in range(i+1):w[j]=a[i,j]
        for k in range(i):
            v=w[k]/t[k,k];t[k,i]=v
            for j in range(k+1,i+1):w[j]-=v*t[k,j]
        if not w[i]>0.:return t,i
        t[i,i]=math.sqrt(w[i])
    return t,-1
def cholesky(a):
    assert a.dtype==np.float64 and a.shape==(len(a),len(a)) and np.isfinite(a).all()
    t,j=factor(np.ascontiguousarray(a))
    if j!=-1:raise np.linalg.LinAlgError("pivot %d"%j)
    assert np.isfinite(t).all()
    return t.T
@njit(fastmath=False,cache=False)
def block(A,B):
    # Tiles of columns; the inner index is visited in descending order.
    # This differs from mA_mm's independent ascending scalar dot products.
    n,m=A.shape;l=B.shape[1];r=np.zeros((n,l))
    for i in range(n):
        for j in range(0,l,256):
            for k in range(m-1,-1,-1):
                t=A[i,k]
                for h in range(j,min(j+256,l)):r[i,h]+=t*B[k,h]
    return r
def mm(A,B):
    assert A.dtype==B.dtype==np.float64 and A.ndim==B.ndim==2 and A.shape[1]==B.shape[0]
    return block(np.ascontiguousarray(A),np.ascontiguousarray(B))
@njit(fastmath=False,cache=False)
def summed(x):
    # Balanced addition tree, depth ceil(log2(n)).
    y=x.copy();r=len(y)
    if r==0:return 0.
    while r>1:
        for i in range(r//2):y[i]=y[2*i]+y[2*i+1]
        if r%2:y[r//2]=y[r-1]
        r=(r+1)//2
    return y[0]
@njit(fastmath=False,cache=False)
def rows(x):
    y=np.empty(len(x))
    for i in range(len(x)):y[i]=summed(x[i])
    return y
def total(x,axis=None):
    assert x.dtype==np.float64
    if axis is None:return np.float64(summed(x.ravel()))
    assert x.ndim==2 and axis in (0,1)
    return rows(np.ascontiguousarray(x.T if axis==0 else x))
def trace(x):return total(np.diag(x))
def dot(x,y):
    assert x.ndim==1 and x.shape==y.shape
    return total(x*y)
def square(x):
    # Preserve the exact operation on Arb balls and arbitrary rationals.
    if isinstance(x,(float,np.float64)):return x*x
    return x**2
@lru_cache(maxsize=32)
def elementary(x,hyperbolic):
    with localcontext() as c:
        c.prec=100;d=Decimal.from_float(float(x))
        assert abs(d)<100
        y=(d.exp()+(-d).exp())/2 if hyperbolic else d.exp()
        # Decimal.exp is correctly rounded. Close to 1 both guard endpoints
        # must land on the same binary64, even allowing 1e-80 relative error.
        lo,hi=float(y*(1-Decimal('1e-80'))),float(y*(1+Decimal('1e-80')))
        assert lo==hi
        return lo
def exp(x):return elementary(x,False)
def cosh(x):return elementary(x,True)


def observe(kind,X,budget,shift,extra):
    """Side receipt for each matrix actually checked, independent of decisions."""
    import os,hashlib,sys,json
    from pathlib import Path
    assert X.ndim==2 and X.shape[0]==X.shape[1] and X.dtype==np.float64 and np.isfinite(X).all()
    name='-'.join([kind,sys.argv[1],os.environ.get('MATA_PRODUCTS','reverse')])
    path=Path('cert_details')/(name+'.jsonl')
    path.parent.mkdir(parents=True,exist_ok=True)
    sha=hashlib.sha256(np.ascontiguousarray(X,dtype='<f8').tobytes()).hexdigest()
    o=dict(sha=sha,dim=len(X),budget=float(budget).hex(),shift=float(shift).hex(),check=float(extra).hex())
    if (path.parent/'matrices').is_dir():
        t=path.parent/'matrices'/sha
        if not t.exists():t.write_bytes(np.ascontiguousarray(X,dtype='<f8').tobytes())
        assert hashlib.sha256(t.read_bytes()).hexdigest()==sha
    with path.open('a') as f:f.write(json.dumps(o,sort_keys=True)+'\n')

