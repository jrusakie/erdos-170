"""Exact shape and conservative inverse gates, supplemental to every historical check."""
from fractions import Fraction as Q
from math import comb
import re

def require(test, message):
    if not test: raise ValueError(message)

def nonnegative(c):
    # Derivative in the normalized coordinate. A positive scale relates it to x.
    d=[j*x for j,x in enumerate(c) if j] or [Q(0)]
    n=len(d)-1
    r=[2**i*sum((-1)**(j-i)*comb(j,i)*d[j] for j in range(i,n+1)) for i in range(n+1)]
    b=[sum(r[i]*comb(k,i)/comb(n,i) for i in range(k+1)) for k in range(n+1)]
    def prove(v,depth):
        if min(v)>=0:return True
        if min(v[0],v[-1])<0 or depth==0:return False
        lo,hi=[v[0]],[v[-1]]
        while len(v)>1:
            v=[(u+w)/2 for u,w in zip(v,v[1:])]
            lo.append(v[0])
            hi.append(v[-1])
        return prove(lo,depth-1) and prove(hi[::-1],depth-1)
    return prove(b,16)

def shape(data):
    a,b=Q(data['a']),Q(data['b'])
    x=[Q(int(r),int(s)) for r,s in data['breaks']]
    require(0<a<1 and 0<b<Q(1,2) and len(x)==14 and x[0]==b and x[-1]==1 and 1-b in x,'domain')
    require(all(l<r for l,r in zip(x,x[1:])),'order')
    require(len(data['h'])==len(x)-1 and data['n']==28,'pieces')
    require(all(len(s)==28 and all(isinstance(z,str) and re.fullmatch(r'-?\d+(?:\.\d+)?',z) for z in s) for s in data['h']),'coefficients')
    # Match the exact plateau imposed by code/refaudit/data.py.
    h=[list(map(Q,v)) if l<1-b else [1/a] for l,v in zip(x,data['h'])]
    ends=[(sum((-1)**j*t for j,t in enumerate(row)),sum(row)) for row in h]
    downs=[i for i in range(1,len(h)) if ends[i][0]<ends[i-1][1]]
    slopes=[i+1 for i,c in enumerate(h) if not nonnegative(c)]
    return dict(pieces=len(h),joins=len(h)-1,downward=downs,unproved_derivatives=slopes,
                nondecreasing=not downs and not slopes,left=str(ends[0][0]),
                height=str(max(abs(v) for e in ends for v in e)))

def inverse(log):
    # Retain the two-ULP decimal rule in the adverse direction, and also
    # require the complete dyadic upper endpoint used to emit that decimal.
    require(log.startswith('A^-T n=600:') and log.count('norm of the inverse')==1,'identity')
    matches=re.findall(r'norm of the inverse <= ([0-9]+\.[0-9]{18})\s',log)
    dy=re.findall(r'^K_upper_dyadic ([1-9]\d{0,80}) (-?\d{1,4})$',log,re.M)
    require(len(matches)==len(dy)==log.count('K_upper_dyadic')==1,'missing or duplicate upper endpoint')
    v=Q(matches[0])
    step=Q(1,10**18)
    actual=Q(int(dy[0][0]))*Q(2)**int(dy[0][1])
    require(v-step<actual<=v,'upper decimal disagrees with dyadic endpoint')
    return v+2*step


def mass_check(table,printed):
    # Recompute the radii using the exact rational endpoints and check both
    # the old inclusion and the new enclosure. The signed correction is a
    # separate check on the rounded digits, never an equality assertion.
    z=table['mass_bounds']
    data={k:Q(v) for k,v in z['inputs'].items()}
    require(all(v>=0 for v in data.values()) and 0<data['length']<=1 and data['c']>0,'mass signs')
    ra,rh,wt=data['ra'],data['rh'],data['W1']
    rem=wt*(ra*rh+rh*rh)+data['e5']*ra+data['e3']*rh*data['length']+data['G0']**2/(4*data['c'])
    dual=wt*data['e1']+rem
    require(0<rem==Q(z['tail']) and dual==Q(z['dual_radius'])<data['direct'],'dual radius')
    l,r=map(Q,z['nominal'])
    il,ir=map(Q,z['signed_integral'])
    require(l<=r and il<=ir and max(abs(il),abs(ir))<=wt*data['e1'],'signed residual')
    def pair(t):return Q(t['lo']),Q(t['hi'])
    def directed(t,lo,hi):
        u,v=pair(t)
        require(u<=lo<=hi<=v and max(lo-u,v-hi)<Q(1,10**84),'outward rounding')
        return u,v
    b=table['table']['m*']
    lo,hi=directed(b,l-dual,r+dual)
    s,t=directed(z['signed'],l-ir-rem,r-il+rem)
    m=re.fullmatch(r'\[([0-9.]+) \+/- ([0-9.]+)\]',b['mid'])
    require(m is not None,'missing mass ball')
    center,rad=map(Q,m.groups())
    require((center-rad,center+rad)==(lo,hi),'inconsistent mass display')
    x=Q(printed)
    half=Q(1,2*10**len(printed.split('.')[1]))
    a,c=pair(z['legacy'])
    require(a<lo<=x<=hi<c and lo<=s<t<=hi,'containment')
    require(x-half<lo and hi<x+half,'mass rounding')
    return True

