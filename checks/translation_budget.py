#!/usr/bin/env python3
"""Exact scalar part of the proof by translation. Standard library only."""
from fractions import Fraction as Q
from math import comb, factorial
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from band import exp_upper


def need(p,name):
    if not p:
        raise ArithmeticError(name)


def add(*a):
    return [sum((p[j] for p in a if len(p)>j),Q(0)) for j in range(max(map(len,a)))]


def scale(p,c):
    return [c*z for z in p]


def mul(p,q):
    out=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j]+=x*y
    return out


def prove(p,a,b,tag):
    a,b=Q(a),Q(b)
    need(a<b,tag+' orientation')
    n=len(p)-1
    co=[sum(comb(i,j)*p[i]*a**(i-j) for i in range(j,n+1))*(b-a)**j for j in range(n+1)]
    bern=[sum(co[j]*comb(i,j)/comb(n,j) for j in range(i+1)) for i in range(n+1)]
    need(min(bern)>0,tag+' coefficient')
    printed={'middle':'.0001445','Chebyshev':'.000009775','central':'.002126','edge':'.000969'}
    need(min(bern)>Q(printed[tag]),tag+' printed coefficient')
    print(tag,'strictly positive Bernstein coefficients, scaled lower bound',
          min(bern)*10**10//1,'* 10^-10',flush=True)


def budget():
    v,vs,s2,t2=map(Q,('1.63e-5','2.243e-8','.000174','.000207'))
    need(s2+2*v<t2 and t2<Q('.01439')**2 and s2<Q('.0132')**2,'variances')
    need(vs>Q('.95')*(Q('.055')/358)**2 and Q('2.74e-7')+2*vs<Q('3.19e-7'),'small')
    b,u,e,g,k=map(Q,('.16019','.006212','.055','.004416','1.3'))
    cap=Q(81,128)
    L1=e*exp_upper(1-b)**4
    L2=e*exp_upper(1-2*b)**4
    need(L1<Q('1.58221') and L2<Q('.835'),'weights')
    # Constant terminal piece and its remainder.
    cs=Q('1.60783')
    mass=1+2*Q('1.025')*(1+k)*s2
    need(exp_upper(Q('.22'))<Q('1.2461') and
         (exp_upper(Q('.22'))+Q(1)/sum(Q('.22')**j/factorial(j) for j in range(10)))/2<Q('1.025'),
         'tilted integral')
    need(cs*Q('.011338')*L1*mass+Q('.00061')<Q('.03'),'linear term')
    tail=u*Q('13.455223')/2+Q('.11')*(Q('8.79791')+Q('92.62644')*u)/6
    need(cs*k*(s2/2)*L2*tail<Q('.000035'),'terminal tail')
    for w,c in ((v,'1.67e-4'),(vs,'1e-6')):
        r=Q(c)-9*w
        need(r>0 and r*r>Q('.00653')**2*w/2,'D loss')
    # C and the four excess prices.
    err=(s2*(Q('8.11135')+u*(Q('82.83283')+u*Q('230.05697')))+
         Q('.0132')*(Q('.258424')+u*(Q('9.852252')+u*Q('46.163372'))))/2
    e0=Q('5.9053e-4')
    hp=k*L1*(Q('1.595913')+u*Q('5.282905'))+u*Q('5.895825')
    costs=(g+e0/2)*Q('1.298276')+(g+Q('2.4125e-4'))*hp
    need(err<Q('.0029') and costs<Q('.022') and Q('.083')-err-costs>Q('.058'),
         'excess lower')
    need(e0*(Q('1.08')*(Q('4.5')+Q('3.6')))**2<Q('.0453'),'excess coupling')
    # Price at a crossing, including the two Phi terms.
    m,j,d=map(Q,('.2015','2.36','6.95'))
    lm=k*e*exp_upper(Q('.2'))
    need(Q('.19856')+lm*u*Q('5.282905')<m and
         Q('.161928486')+u*Q('5.895825')+lm*u*Q('5.282905')<m,
         'crossing heights')
    need(Q('1.943628')+u*Q('17.715991')+lm*Q('3.454309')<j and
         (Q('12.945')+u*Q('152.08937'))/2<d,'crossing slopes')
    J=lambda y:cap*(m+j*y+d*y*y)*Q('.0005')
    need(J(Q('.02'))*v/Q('.03')**2<Q('.000002') and
         J(Q('.02'))*vs/Q('.03')**2<Q('3e-9') and
         J(Q('.05'))/2<Q('.0001'),'short crossings')
    need((1-Q('.54')*(1-2*v/Q('.01')**2)/2)/2<Q('.41'),'central probability')
    # Margins. Reserve 1e-9 in n for all polynomial transfers.
    need(Q('.0283')/Q('.2')<Q('.1425'),'norm remainder')
    l=[Q('.1475'),Q(6)]
    rho=Q('.8825')
    shift=[b,Q(-1)]
    R=[-Q('1e-9'),-Q('.03'),Q('3.42')]
    def initial(law,width,cross):
        return add(R,[-law-cross-width*Q('.065'),-width*20],scale(mul(l,l),-g))
    large=initial(Q('.000167'),s2/2,Q('.000002'))
    small=initial(Q('.000001'),Q('2.74e-7')/2,Q('3e-9'))
    for tag,a,loss in (('small',small,'.00021847'),('large',large,'.00044696')):
        p=add(a,[Q(loss)])
        # On an interior vertex the middle Bernstein coefficient can
        # be negative. The exact quadratic minimum works in all cases.
        need(p[2]>0 and 4*p[0]*p[2]>p[1]**2,tag+' quadratic')
        need(a[0]-a[1]**2/(4*a[2])>-Q('.000206739' if tag=='small' else '.000390687'),
             tag+' printed minimum')
        print(tag,'gap loss upper (billionths)',-((a[0]-a[1]**2/(4*a[2]))*10**9//1))
    prove(initial(Q('.000167'),s2/2,Q('.0001')),'.02','.05','middle')
    rest=add(R,[-Q('.000167')-Q('.000035')-s2/2*Q('.86')-g*rho*rho,-s2/2*32])
    priced=add(mul(rest,mul(shift,shift)),scale(add([m/2],scale(shift,j/8),
              scale(mul(shift,shift),d/2)),-cap*t2))
    prove(priced,'.05','.14','Chebyshev')
    prove(add(rest,[-cap*(m*Q('.41')+j*t2/Q('.08')+d*t2/2)]),'.14','.15','central')
    need(m>j*(Q('.16020')-Q('.15')),'last coefficient')
    prove(add(rest,[-cap*(m+j*(Q('.01439')-b)+d*t2)/2,-cap*j/2]),'.15','.16020','edge')
    print('TRANSLATED BUDGET PASS')


if __name__=='__main__':
    budget()
