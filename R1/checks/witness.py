"""Find and independently check a short obstruction to 2.4421.
The update is a heuristic only. All acceptance tests use exact integers.
No search or Python execution is trusted by the Lean proof.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import re
import sys

m, U = 256, 100000
A, B = 62660*m, m*U**2
def pack(v):
    return sum(x << (64*i) for i,x in enumerate(v))
def fast(v):
    # Used only to propose the witness.
    x = (pack(v) * pack(reversed(v))) >> (64*(m-1))
    return [(x >> (64*i)) % (1 << 64) for i in range(m+1)]
def propose():
    v = [U]*m
    for step in range(160):
        c = fast(v)
        w = [max(0,(B - min(c[i:i+2]) + A - 1)//A) for i in range(m)]
        a = list(map(max, v, w))
        if (A+sum(a))**2*10000 < m*B*24421:
            print('first feasible proposal below threshold at update',step)
            return a
        u = [(2*x+y)//3 for x,y in zip(v,w)]
        if u == v:
            break
        v = u
    return a
def require(test, name):
    if not test: raise ValueError(name)
def verify(v):
    require(len(v)==m and all(0<=x<10**6 for x in v),'range')
    c = [sum(v[i]*v[i+d] for i in range(m-d)) for d in range(m+1)]
    h = [A*v[i]+c[i+j]-B for i in range(m) for j in (0,1)]
    cost = Q((A+sum(v))**2,m*B)
    print('m,A,B,sum,max =',m,A,B,sum(v),max(v))
    print('min slack =', min(h))
    print('cost squared =',cost,'(decimal for orientation only)',float(cost))
    print('first positive index =',next(i for i,x in enumerate(v) if x))
    print('residual in punctured first cell', Q(sum(h[:2]),m*B))
    require(min(h)>=0, 'negative row slack')
    require(cost < Q(24421,10000),'insufficient upper bound')
    return c,h,cost
def circle(v,c,h,cost):
    a=Q(A,m*U)
    Z=cost-2
    require(all(x==0 for x in v[:35]) and v[35]>0,'gap')
    require(a==Q(3133,5000) and a*a<Z<Q(665,1000)**2,'atom and total')
    require(c[:2]==[3225845913064,3213022435495],'first two correlations')
    residual=Q(sum(h[:2]),m*B)
    require(residual>(Q(665,1000)-a)**2,'arc obstruction')
    alpha=Z-Q(77,10000)
    require(Q(426768,10**6)<alpha<Q(434468,10**6),'(4.1)')
    require(Q(422451,10**6)**2<Z/cost<Q(425506,10**6)**2,'(4.2)')
    require(2*a*a>Z,'residual transforms strictly positive')
    # The principal square root of the residual in the convolution
    # algebra is a point mass a plus a series of total variation
    # at most a-sqrt(2a^2-Z). Even its signed part is too small.
    rmax=Q(41,1000)
    require(a>rmax and (a-rmax)**2<2*a*a-Z and rmax**2<residual,
            'signed principal root bound')
    print('ARC PASS residual',residual,'> 41^2 / 10^6 and TV remainder < 41/1000')
    # A signed principal-Fourier-root interpretation is tested separately.
    # Taylor to order 23, errors bounded by the first omitted absolute
    # remainder with |24th derivative| <= 1 on the real axis.
    def trig(x):
        return [sum((-1)**j*x**(2*j+k)/factorial(2*j+k) for j in range(12))
                for k in (0,1)]
    def error(x): return x**24/factorial(24)
    def critical(x):
        cs,sn=trig(x)
        return x*cs-sn
    q=Q(44934094,10**7)
    r=Q(44934095,10**7)
    require(critical(q)<-(q+1)*error(q) and critical(r)>(r+1)*error(r),'sinc bracket')
    # sin(t)/t = integral_0^1 cos(tx) dx is 1/2-Lipschitz.
    sinc=-2*trig(q)[1]/q
    eps=2*error(q)/q+r-q
    require(alpha<sinc-eps and sinc+eps<Z,'(3.7) and (3.10)')
    require((sinc-eps)/Z>Q(9822,10000),'first residual Fourier coefficient')
    # Integral of the Taylor polynomial against the actual step density.
    M=Q(A+sum(v),m*U)
    imag=sum(Q((-1)**j,factorial(2*j+2))*q**(2*j+1)*
         sum(v[i]*((i+1)**(2*j+2)-i**(2*j+2)) for i in range(m))/(m**(2*j+2)*U)
         for j in range(12))
    err=(M-a)*(error(q)+r-q)
    require(imag-err>Q(7,1000),'unrotated first moment is nonreal')
    print('CIRCLE PASS',alpha,'beta squared',Z/cost,'first sine moment > 7/1000')
def compare_file(v):
    path=Path(__file__).resolve().parents[1]/'Ruler170/Witness.lean'
    src=path.read_text(encoding="utf-8")
    for name,value in [('X',pack(v)),('atom',A),('target',B)]:
        found=re.findall(r'^def '+name+r' : ℕ := (0x[\da-f]+|[0-9]+)$',src,re.M)
        require(len(found)==1 and int(found[0],0)==value,'Lean '+name)
    print('IDENTICAL Lean vector and constants')
if __name__ == '__main__':
    v=propose()
    c,h,cost=verify(v)
    circle(v,c,h,cost)
    compare_file(v)
    if '--print' in sys.argv: print(v)
