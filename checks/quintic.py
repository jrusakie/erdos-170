#!/usr/bin/env python3
"""A check of the short note's quintic by rational interpolation.

Only the Python standard library is needed. The lower bound below is
on the autocorrelation, giving an upper bound on the ruler constant.
This check does not read the Lean proof or the numerical archive.
"""
from fractions import Fraction as Q
from math import comb
from functools import cache

A,B,W=map(Q,('0.6266','0.1602','1.5959'))
C=tuple(map(Q,('1.11','0.928','-0.352','-0.149','0.05','0.009')))
R=1-B

def f(t):
    if t<B or t>1:return Q(0)
    if t>R:return W
    return sum(c*(3*t-Q(3,2))**i for i,c in enumerate(C))

@cache
def weights(n):
    """Inverse of the Bernstein evaluation matrix at n+1 interior points."""
    table=[]
    for i in range(n+1):
        u=Q(i+1,n+2)
        table.append([comb(n,j)*u**j*(1-u)**(n-j) for j in range(n+1)] +
                     [Q(int(i==j)) for j in range(n+1)])
    for i in range(n+1):
        row=table[i]=[x/table[i][i] for x in table[i]]
        for k,r in enumerate(table):
            if k!=i:table[k]=[x-r[i]*y for x,y in zip(r,row)]
    return [r[n+1:] for r in table]

def bernstein(n,f,l,h):
    v=[f(l+(h-l)*Q(i+1,n+2)) for i in range(n+1)]
    return [sum(a*b for a,b in zip(r,v)) for r in weights(n)]

def integral(n,f,knots):
    # Every Bernstein polynomial of degree n has integral 1/(n+1) on [0,1].
    return sum((r-l)*sum(bernstein(n,f,l,r))/(n+1)
               for l,r in zip(knots,knots[1:]) if l<r)


def density(t,atom):
    if t>=R:
        return atom*f(t)
    knots=sorted({B,1-t,max(B,R-t),min(R,1-t)})
    return atom*f(t)+integral(10,lambda x:f(x)*f(x+t),knots)


def lower(atom=A,cut=Q('.999899')):
    output=[]
    nodes=[0,B,R-B,R,1]
    for l,r in zip(nodes,nodes[1:]):
        row=bernstein(11,lambda t:density(t,atom),l,r)
        if min(row)<cut:
            raise ValueError('lag strip '+str(l)+' to '+str(r))
        output.append(min(row)*10**6//1)
    return output


def main():
    if min(bernstein(5,f,B,R))<0:
        raise ValueError('negative quintic')
    mass=A+integral(5,f,[B,R,1])
    bound=mass**2/Q('.999899')
    if mass!=Q(243921007760329788419,156250000000000000000) or bound>=Q('2.4373'):
        raise ValueError('mass or square')
    print('MASS',mass)
    print('SQUARE BOUND',bound)
    row=lower()
    if row!=[1000104,999899,999942,999990]:
        raise ValueError('coefficient minima')
    print('BERNSTEIN FLOOR',*row)
    for atom,floor in [(Q('.625'),Q('.999899')),(A,Q('.9999'))]:
        try:
            lower(atom,floor)
        except ValueError as e:
            if str(e)!='lag strip 801/5000 to 1699/2500':
                raise
            print('REJECTED certificate',atom,floor,e)
        else:
            raise ValueError('alteration accepted')
    print('QUINTIC PASS 6 signs, 48 coefficients, 2 controls')


if __name__=='__main__':
    main()
