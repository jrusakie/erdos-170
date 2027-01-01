"""Monotonicity-preserving exact endpoint projection of a piecewise polynomial."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
def decimals(x,places):
    integer=Q(x)*10**places
    assert integer.denominator==1
    s=str(abs(integer.numerator)).zfill(places+1)
    return ('-' if integer<0 else '')+s[:-places]+'.'+s[-places:]
def project(data,mode='linear'):
    a,b=Q(data['a']),Q(data['b'])
    knots=[Q(int(r),int(s)) for r,s in data['breaks']]
    n=knots.index(1-b)
    pol=[list(map(Q,v)) for v in data['h'][:n]]
    left=[sum(c*(-1)**k for k,c in enumerate(p)) for p in pol]
    right=[sum(p) for p in pol]
    # Enforce h(b)=0. At interior boundaries, project the two endpoints
    # onto a common value. Never exceed the 1/a plateau at the final join.
    ends=[Q(0)]+[(r+l)/2 for r,l in zip(right,left[1:])]+[Q(10**90//a,10**90)]
    for i,cs in enumerate(pol):
        n1=len(cs)-1
        dl,dr=ends[i]-left[i],ends[i+1]-right[i]
        if mode=='linear':
            cs[0]+=(dl+dr)/2
            cs[1]+=(dr-dl)/2
        elif mode=='cubic':
            cs[0]+=(dl+dr)/2
            cs[1]+=3*(dr-dl)/4
            cs[3]-=(dr-dl)/4
        elif mode=='conservative':
            # Preserve the integral over each piece via a zero-mean quadratic.
            cs[0]-=(dl+dr)/4
            cs[1]+=(dr-dl)/2
            cs[2]+=3*(dl+dr)/4
        elif mode=='lobatto':
            # Endpoint cardinal polynomials on the Chebyshev-Lobatto grid
            u0,u1=[1],[0,2]
            for j in range(2,n1):
                u0,u1=u1,[v-w for v,w in zip([0]+[2*y for y in u1],u0+[0,0])]
            for j,c in enumerate([v+w for v,w in zip(u1+[0],[0]+u1)]):
                cs[j]+=c*(dr+(-1)**j*dl)/(2*n1)
        elif mode=='hermite':
            # Fix the slope at the horizontal join. Preserve the derivative
            # at the other endpoints. Preserve both endpoint values.
            slope=sum(j*z for j,z in enumerate(cs)) if i==n-1 else Q(0)
            cs[0]+=(dl+dr)/2+slope/4
            cs[1]+=3*(dr-dl)/4+slope/4
            cs[2]-=slope/4
            cs[3]-=(dr-dl)/4+slope/4
        else: raise ValueError(mode)
        assert sum(cs)==ends[i+1] and sum(c*(-1)**j for j,c in enumerate(cs))==ends[i]
    new=[[decimals(z,110) for z in cs] for cs in pol]+data['h'][n:]
    return dict(data,h=new)

