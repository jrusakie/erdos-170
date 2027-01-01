#!/usr/bin/env python3
"""Independent envelope proof for the 26 fixed mixtures, Appendices E and G.

Compute moments by primitives at 1 and at the edge, with no quadrature.
Prove the two leakage limits from the profile column by adaptive dyadic
subdivision, using the maximal exact tilt. No lag grid or binary summation.
"""
import argparse
import json
from pathlib import Path
import re
import sys
from math import comb, factorial
from fractions import Fraction as Q

from flint import acb, arb as A, ctx, fmpq

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from band import R, jets, product, moment, need

ctx.prec = 256
PI, I = A.pi(), acb(0, 1)
PROFILE = product(R, (1,-3,3,-1))
ROOT = HERE.parent


def a(v):
    if isinstance(v, A):
        return v
    q = Q(v)
    return A(fmpq(q.numerator,q.denominator))


def primitive(n, lo, hi):
    return (hi/lo).log() if n == -1 else (hi**(n+1)-lo**(n+1))/(n+1)


def waves(r):
    # J_n=integral_1^r x^n exp(ix) dx. d(x^n exp(ix))/dx gives the recurrence.
    r, one = A(r), A(1)
    er, e1 = (I*r).exp(), I.exp()
    j = {-1: acb(r.ci()-one.ci(), r.si()-one.si())}
    for n in range(0,11):
        j[n] = (er*r**n-e1-n*j[n-1])/I
    for n in range(-1,-11,-1):
        j[n-1] = (er*r**n-e1-I*j[n])/n
    return j


def small(second):
    coeff = [Q((-1)**k,factorial(2*k+2)) if second else
             Q((-1)**k,factorial(2*k))*moment(PROFILE,2*k) for k in range(39)]
    # Uniform absolute error on [0,1] at most 1/78! for either series.
    return [a(sum(c/(2*k+p+1) for k,c in enumerate(coeff)))+A(0,a(Q(1,factorial(78))))
            for p in range(11)]


SMALL = [small(False), small(True)]
LEFT, RIGHT = jets(PROFILE)


def moments(r, second):
    ex = waves(r)
    pmax = 8 if second else 10
    raw = []
    for p in range(pmax+1):
        val = SMALL[int(second)][p]
        if second:
            val += primitive(p-2,A(1),A(r))-ex[p-2].real
        else:
            for k in range(3,11):
                if k%2:
                    val += a((-1)**((k+1)//2)*LEFT[k])*primitive(p-k-1,A(1),A(r))
                val += a((-1)**k*RIGHT[k])*(ex[p-k-1]*I**(-1-k)).real
        raw.append(2*val/PI)
    order = 2 if second else 3
    return [sum(a(Q((-1)**k*comb(order,k),r**(2*k)))*raw[p+2*k]
                for k in range(order+1)) for p in range(5)]


def majorant(d, second):
    # In y=z-s the profile is P(+(z-y)) or P(-(z-y)). Split each
    # half at a rational switch. Both envelopes are valid everywhere.
    if second:
        prof, power, flat, tail = [Q(1),Q(-1)], 3, Q(16*d,15), Q(40,d**2)
        switch = Q(334716475,10**8*d)
    else:
        prof, power, flat, tail = PROFILE, 4, Q(16*d,35), Q(2224,d**3)
        switch = Q(835,100*d)
    flat, tail = a(flat), a(tail)
    w = [[a(comb(i,j)*prof[i]) for i in range(j,len(prof))] for j in range(len(prof))]
    def value(x):
        z = a(x)
        zp = [z**j for j in range(len(prof))]
        tot = A(0)
        for side, lo, hi in ((1,x-1,x),(-1,x,x+1)):
            cut = min(max(switch, lo), hi)
            sub = A(0)
            for j, coefficients in enumerate(w):
                c = sum(q*zp[k]*side**k for k,q in enumerate(coefficients))*(-side)**j
                if lo < cut:
                    sub += c*flat*primitive(j,a(lo),a(cut))
                if cut < hi:
                    sub += c*tail*primitive(j-power,a(cut),a(hi))
            tot += sub
        need(tot>0, 'nonpositive majorant')
        return tot
    return value


def leakage(d, second, mass, claimed):
    theta = a('.95').sqrt()
    origin = theta.cos()**2
    prefactor = a('.11' if second else '.055').exp()/(2*PI*mass)
    major = majorant(d,second)
    leaves, deepest = 0, 0
    def weight(x):
        return origin-(theta*a(x)).cos()**2 if theta*a(x)<PI/2 else origin
    def visit(lo, hi, left, right, level):
        nonlocal leaves, deepest
        if right*(prefactor*left)**2 < claimed:
            leaves += 1
            deepest = max(level,deepest)
            return
        need(level<35, 'leakage obstruction '+str((d,second,lo,hi)))
        mid = (lo+hi)/2
        visit(lo,mid,left,weight(mid),level+1)
        visit(mid,hi,major(mid),right,level+1)
    # The last subinterval extends to infinity since d(2) is already maximal.
    visit(Q(1),Q(2),major(Q(1)),origin,0)
    return leaves, deepest


def test_shape(x,m):
    d,n,eta = x['c'],x['c_next'],Q(x['eta'])
    need(x['eta']==m['eta']==x['filtB']['eta'] and d==m['c'] and n==m['c_next'],
         'shape identity')
    eps = Q(1,10**15)
    need(0<eta<1 and 25*(1-eps)**2<=eta**2*d**3<=25*(1+eps)**2 and
         eta**2*d**3>=Q(49,2),'weight')
    h,j = moments(d//2,False), moments(d,True)
    z,w = h[0],j[0]
    t = a(eta)
    for k,y in (('Z1',z),('Z2',w)):
        need(a(x[k][0])<y<a(x[k][1]),k+' bracket')
    h2,j2 = h[2]/z,j[2]/w
    p2 = 2*((1-t)*h2+t*j2)
    m4 = (1-t)*(2*h[4]/z+6*h2**2)+t*(2*j[4]/w+6*j2**2)
    need(a(m['p2_lo'])<p2<a(m['p2_hi']) and p2<a(x['p2']), 'p2 interval')
    need(0<m4<a(m['m4_upper']) and m4<a(x['ES4']), 'fourth moment')
    bounds = [(leakage(d,k,u,a(x['L'+str(k+1)]))) for k,u in enumerate((z,w))]
    return z,w,j,p2,m4,sum(b[0] for b in bounds)


def values(path, label, size):
    body = path.read_text().split(r'\label{'+label+'}')[0].rsplit(r'\midrule',1)[1]
    def parse(x):
        field = x.strip().replace('$','').replace(r'\\','').strip()
        return Q(re.sub(r'\\cdot10\^\{(-?\d+)\}',r'e\1',field))
    rows = [[parse(v) for v in x.split('&')] for x in body.splitlines() if '&' in x]
    need(len(rows)==26 and all(len(r)==size for r in rows), 'paper '+label)
    return rows


def match(index, x, m, rows, e, g):
    d,n,eta = x['c'],x['c_next'],Q(x['eta'])
    need(e[:2]==[index+1,d] and g[0]==d and d%2==0 and 358<=d<n,'width')
    z,w,j,p2,m4,cells = test_shape(x,m)
    b = a('.055')/d
    Vtop,Vbot = Q('.95')*(Q('.055')/d)**2,Q('.95')*(Q('.055')/n)**2
    eff = (1-a(eta))*(a('1.0563111')/z)**2+a(eta)
    total = (1-eta)*Q(x['L1'])+eta*Q(x['L2'])
    cost = Q('.6303')*Q('.8833')*total
    C4 = m4/a('.95')**2
    tail = a(eta)*2*j[2]/w*b**2/a('.0602')**2
    need(p2<a(e[4]) and C4<a(e[5]) and tail<a(e[6]) and cost<e[7]*Vbot, 'table E')
    need(p2<a('11.568050') and C4*a(Vtop)<a('1.20e-4') and tail<a('1.18e-6') and
         cost < Q('.0444')*Vbot,'summary E')
    need(a('1.0563111')/z<a('1.0568760') and a('2.4215246')/z*b<a('5.61e-4') and
         j[1]/w*b<a('5.61e-4') and a('15.3007682')/z*b**2<a('2.89e-6') and
         j[2]/w*b**2<a('2.89e-6'),'physical norms')
    need(p2<a(g[2]) and C4<a(g[3]) and eff<a(g[4]) and cost < g[5]*Vbot, 'table G')
    need(eff < a(m['M1eff2_upper']),'G norm used')
    rows = sorted(rows,key=lambda h:h['vlo'])
    need(len(rows)==4 and all(h['vlo']<h['vhi'] for h in rows) and
         all(h['vhi']==k['vlo'] for h,k in zip(rows,rows[1:])), 'four closed cells')
    need(abs(Q(rows[0]['vlo'])/Vbot-1)<Q(1,10**14) and
         abs(Q(rows[-1]['vhi'])/Vtop-1)<Q(1,10**14),'rational endpoints')
    # The actual endpoints of the group are Vbot,Vtop. In the interior
    # either adjoining dyadic may be used, with room for 1e-12 relative error.
    for i, row in enumerate(rows):
        low = Vbot if i==0 else Q(row['vlo'])*(1-Q(1,10**12))
        need(row['eta']==x['eta'] and row['shape']==f'filtB c={d}', 'G weight')
        need(cost < low*Q(row['leakV']), 'G leakage')
        need(eff < a(row['M1sq']) and p2 < a(row['p2_hi']), 'G moment and norm')
    return cells


def from_paper(index, d, n, e, g):
    """Prove the two printed rows for every admissible eta, without saved results."""
    from heapq import heappush, heappop
    need(e[:2]==[index+1,d] and g[0]==d and d%2==0 and 358<=d<n,'width')
    eps = Q(1,10**15)
    need(25*(1-eps)**2>=Q(49,2), 'sign threshold')
    t = A(1,a(eps))/a(d**3).sqrt()*5
    need(t>0 and t<1,'weight')
    need(t.contains(5*a(1-eps)/a(d**3).sqrt()) and
         t.contains(5*a(1+eps)/a(d**3).sqrt()), 'weight enclosure')
    h,j = moments(d//2,False), moments(d,True)
    z,w = h[0],j[0]
    need(z>0 and w>0,'mass')
    h2,j2 = h[2]/z,j[2]/w
    p2 = 2*((1-t)*h2+t*j2)
    m4 = (1-t)*(2*h[4]/z+6*h2**2)+t*(2*j[4]/w+6*j2**2)
    b = a('.055')/d
    Vtop,Vbot = Q('.95')*(Q('.055')/d)**2,Q('.95')*(Q('.055')/n)**2
    for shown,actual,nfig in ((e[2],a(Vtop),6),(e[3],t,5),(g[1],a(Vbot),5)):
        unit = Q(1,10**(nfig-1))
        need(0<shown<1,'summary format')
        while shown < 10**(nfig-1)*unit:
            unit /= 10
        need((shown/unit).denominator==1 and abs(actual-a(shown))<a(unit/2),
             'rounded V or weight')
    eff = (1-t)*(a('1.0563111')/z)**2+t
    C4 = m4/a('.95')**2
    tail = t*2*j[2]/w*b**2/a('.0602')**2
    need(0<p2<a(e[4]) and 0<C4<a(e[5]) and 0<tail<a(e[6]),'table E moments')
    need(p2<a('11.568050') and C4*a(Vtop)<a('1.20e-4') and tail<a('1.18e-6'),
         'summary E')
    need(a('1.0563111')/z<a('1.0568760') and a('2.4215246')/z*b<a('5.61e-4') and
         j[1]/w*b<a('5.61e-4') and a('15.3007682')/z*b**2<a('2.89e-6') and
         j[2]/w*b**2<a('2.89e-6'),'physical norms')
    need(p2<a(g[2]) and C4<a(g[3]) and eff<a(g[4]),'table G moments')
    need(0<e[7]<=Q('.0444') and e[7]<Q('.90')*g[5],'leakage budgets')
    need(Q('.556406')<Q('.6303')*Q('.8833'),'cluster multiplier')

    # Two distinct suprema. Each heap stores the maximum over its own
    # cover (the rightmost interval extends to infinity). Weights included.
    theta = a('.95').sqrt()
    origin = theta.cos()**2
    target = e[7]*Vbot
    factors = [a('.6303')*a('.8833')*weight*(a(y).exp()/(2*PI*mass))**2
               for weight,y,mass in ((1-t,'.055',z),(t,'.11',w))]
    major = [majorant(d, second) for second in (False,True)]
    heaps = [[],[]]

    def offer(k,l,r,left,right):
        # With l<=x<=r, I(x)<=I(l)<=left and d(x)<=right.
        # Priorities are exact dyadic upper endpoints, never floats.
        u = factors[k]*left**2*right
        need(u.is_finite() and u>0, 'panel sign')
        m,f = u.upper().man_exp()
        heappush(heaps[k],(-Q(int(m))*Q(2)**int(f),l,r,left,right))
    for k in (0,1):
        offer(k,Q(1),Q(2),major[k](Q(1)),origin)
    # Alternate between components. Split a largest bound in each.
    for i in range(12000):
        x,y = (-r[0][0] for r in heaps)
        if x+y < target:
            return [len(r) for r in heaps],(x+y)/target
        k = i%2
        _,l,r,left,right = heappop(heaps[k])
        mid = (l+r)/2
        wm = origin-(theta*a(mid)).cos()**2 if theta*a(mid)<PI/2 else origin
        offer(k,l,mid,left,wm)
        offer(k,mid,r,major[k](mid),right)
    raise ArithmeticError('leakage cap, width '+str(d))


def paper_only(e,g):
    delta = [int(x[1]) for x in e]+[41002]
    need(delta[0]==358 and len(delta)==27,'endpoints')
    counts = [0,0]
    worst = Q(0)
    for i,(d,n) in enumerate(zip(delta,delta[1:])):
        cells,used = from_paper(i,d,n,e[i],g[i])
        worst = max(worst,used)
        counts = [x+y for x,y in zip(counts,cells)]
    print('MIXTURES PAPER PASS, 26 weight intervals and 52 separate suprema,',
          sum(counts),'dyadic cells, max ratio %.10f'%float(worst))
    for reason,k,v in (('width',1,Q(359)),('table E moments',4,Q(1)),
                       ('leakage budgets',7,Q(1))):
        bad = e[0][:]
        bad[k] = v
        try:
            from_paper(0,358,430,bad,g[0])
        except ValueError as exc:
            need(str(exc)==reason,'unexpected rejection')
        else:
            raise RuntimeError('mutation accepted '+reason)
    print('MIXTURES PAPER CONTROLS PASS 3 rejections')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,help='working directory passed to verify.py')
    parser.add_argument('--paper',action='store_true',help='use the printed tables alone')
    opt = parser.parse_args()
    data = (opt.work/'tree' if opt.work else ROOT/'certificates')/'data'
    paper = ROOT/'paper/sections'
    e = values(paper/'E-kernels.tex','tab:kernels-two',8)
    g = values(paper/'G-cluster.tex','tab:cluster-two',7)
    if opt.paper:
        need(not opt.work,'--paper uses no archive')
        return paper_only(e,g)
    x = json.loads((data/'asym/shapes.json').read_text())['shapes']
    m = json.loads((data/'core/filters.json').read_text())['filtB']
    p = json.loads((data/'core/assembly.json').read_text())['pieces']
    need(len(x)==len(m)==26 and x[0]['c']==358 and x[-1]['c_next']==41002 and
         all(r['c_next']==s['c'] for r,s in zip(x,x[1:])), 'profile partition')
    cells = 0
    for i in range(26):
        rows = [r for r in p if r.get('c')==x[i]['c']]
        cells += match(i,x[i],m[i],rows,e[i],g[i])
    print('MIXTURES PASS 26 intervals, 52 leakage bounds,',cells,
          'dyadic leaves, 26 rows in each of E and G, 104 uses in G')
    damaged = dict(x[0],eta=0)
    for reason,u,v in (('shape identity',damaged,m[0]),('p2 interval',x[0],dict(m[0],p2_lo=100)),
                       ('Z1 bracket',dict(x[0],Z1=[0,0]),m[0]),
                       ('fourth moment',x[0],dict(m[0],m4_upper=1))):
        try:
            test_shape(u,v)
        except ValueError as exc:
            need(str(exc)==reason, 'wrong rejection')
        else:
            raise RuntimeError('mutation accepted: '+reason)
    print('MIXTURE CONTROLS PASS 4 rejections')


if __name__ == '__main__':
    main()
