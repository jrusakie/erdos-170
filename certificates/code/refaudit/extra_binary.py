"""Fixed reduction order for the discrete diagnostics and two Y proposals.
Only imported by five steps in the additional experiment.
"""
from functools import lru_cache
from fractions import Fraction as Q
import numpy as np
from numba import njit
import binary64 as f
if not __debug__:raise RuntimeError('Assertions required')
def product(a,b):
    if a.ndim==2 and b.ndim==2:return f.mm(a,b)
    if a.ndim==1 and b.ndim==2:return f.mm(a[None,:],b)[0]
    if a.ndim==2 and b.ndim==1:return f.mm(a,b[:,None])[:,0]
    assert a.ndim==b.ndim==1
    return np.float64(f.dot(a,b))
@njit(fastmath=False,cache=False)
def ordered(a):
    s=0.
    for i in range(len(a)):s+=a[i]
    return s
def total(a):
    assert a.ndim==1
    if a.dtype.kind in 'biu':return a.sum()
    assert a.dtype==np.float64
    return np.float64(ordered(a))
@njit(fastmath=False,cache=False)
def product_array(a,b,offset,n):
    out=np.zeros(n)
    for i in range(len(a)):
        if a[i]==0.:continue
        for j in range(max(offset-i,0),min(offset+n-i,len(b))):
            out[i+j-offset]+=a[i]*b[j]
    return out
def conv(a,b,mode='full'):
    assert a.ndim==b.ndim==1 and len(a)==len(b) and mode in ('same','full')
    assert np.isfinite(a).all() and np.isfinite(b).all()
    n=len(a)
    if mode=='same':
        assert n%2==1
        return product_array(a,b,n//2,n)
    return product_array(a,b,0,2*n-1)
def cosh(x):
    return (f.exp(x)+f.exp(-x))/2
@lru_cache(maxsize=16384)
def leg(n,x):
    assert n>=0 and int(n)==n
    x=Q(x)
    a,b=Q(1),x
    for i in range(n):
        a,b=b,((2*i+3)*x*b-(i+1)*a)/(i+2)
    return float(a)
def legendre(n,x):
    return np.array([leg(int(n),float(i)) for i in x])
def power(a,b):
    assert int(b)==b and b>=0
    v=1.
    for _ in range(b):v=v*a
    return v


def square(a):return a*a
