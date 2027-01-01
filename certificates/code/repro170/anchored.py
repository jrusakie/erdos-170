"""Construct an alternative input on the published grid. No acceptance tests or thresholds are read here."""
from fractions import Fraction as Q
import hashlib,json,sys
from pathlib import Path
from math import comb
from shape_project import decimals, project

def integral(rows,knots):
    return sum((r-l)*sum(v/(j+1) for j,v in enumerate(row) if j%2==0)
               for l,r,row in zip(knots,knots[1:],rows))

def readh(d,knots,k):
    return [list(map(Q,v)) for v in d['h'][:k]]+[[1/Q(d['a'])]]*(len(knots)-1-k)

def rnd(q,places=90):
    return Q(round(q*10**places),10**places)

def construct(archive,seed):
    # Keep both scalar parameters, the grid and the integral of the archived profile.
    assert archive['b']==seed['b'] and archive['breaks']==seed['breaks']
    x=[Q(int(r),int(s)) for r,s in archive['breaks']]
    a,b=Q(archive['a']),Q(archive['b'])
    k=x.index(1-b)
    target=Q(Path('data/repro170/integral.txt').read_text().strip())
    coeff=readh(seed,x,k)
    # A cubic lift matches the plateau. A quartic bubble preserves the integral.
    # Both vanish at b, and have zero slope at 1-b.
    delta=1/a-1/Q(seed['a'])
    bubble=30*(target-integral(coeff,x)-delta/2)/(1-2*b)
    f=[0,0,3*delta+bubble,-2*(delta+bubble),bubble]
    for i,(l,r) in enumerate(zip(x[:k],x[1:])):
        center=((r+l)/2-b)/(1-2*b)
        width=(r-l)/2/(1-2*b)
        for j in range(len(f)):
            coeff[i][j]+=rnd(width**j*sum(comb(m,j)*f[m]*center**(m-j) for m in range(j,len(f))))
    lifted=dict(seed,a=archive['a'],h=[[decimals(z,90) for z in v] for v in coeff[:k]]+seed['h'][k:])
    q=project(lifted,'hermite')
    H=readh(q,x,k)
    # The adjoint is normalized by <w,h>=1. All residuals must be rechecked.
    scale=sum((r-l)*sum(v*u/(j+m+1) for j,v in enumerate(cs) for m,u in enumerate(ws) if (j+m)%2==0)
            for l,r,cs,ws in zip(x,x[1:],H,[list(map(Q,w)) for w in seed['w']]))
    assert scale>0
    q['w']=[[decimals(rnd(Q(z)/scale),90) for z in row] for row in seed['w']]
    print('integral change',float(integral(H,x)-target),'adjoint correction',float(scale-1))
    return q

