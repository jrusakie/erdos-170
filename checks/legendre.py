#!/usr/bin/env python3
"""Alternative proof of (K1)--(K4) for all five finite Legendre filters.

Start at the decimal strings in Appendix E, normalise by the actual 2*m0.
Exact rational convolution by a beta integral. One strip per profile, no
floating endpoints or fitted leakage constants. Never import a generator.
"""
import argparse
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import json
import re
import numpy as np
from flint import fmpq as Q, fmpq_poly as P, fmpz_poly as ZP, arb as A, arb_mat, arb_poly, ctx

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / 'paper' / 'sections'
TH = Q(19,20)
ALPHA = Q(11,100)
RHO = ALPHA/2
VS = TH*(RHO/358)**2
D = (Q(1327,100), Q(16), Q(21), Q(87,2), Q(80))
NAMES = ('A','B','C','G43','G80c')
# Claim, not input to an evaluation of the transform.
CAPS = ('1.888e-6','8.395e-7','2.627e-7','2.027e-8','5.187e-10')
ORDER = 24
X = P([0,1])


def q(v):
    f = Fraction(v)
    return Q(f.numerator, f.denominator)


def check(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def coefficients(src):
    sums = {}
    out = {k:{} for k in NAMES}
    for line in src.splitlines():
        if '&' not in line or r'\texttt{' not in line:
            continue
        fields = [f.strip() for f in line.removesuffix(r'\\').split('&')]
        def decimal(k):
            return re.fullmatch(r'\\texttt\{([0-9e.+\-]+)\}', fields[k]).group(1)
        if len(fields) == 4 and fields[0] in NAMES:
            sums[fields[0]] = (int(fields[1].strip('$')), q(decimal(2)), q(decimal(3)))
        if not fields[0].isdigit():
            continue
        def put(name, j, s):
            check(j not in out[name], 'duplicate entry')
            out[name][j] = s
        if len(fields) == 4:
            for j,name in enumerate(NAMES[:3],1):
                if fields[j]:
                    put(name, int(fields[0]), decimal(j))
        elif len(fields) == 6:
            for j,name in enumerate(('G43','G80c','G80c')):
                if fields[2*j]:
                    put(name, int(fields[2*j]), decimal(2*j+1))
    result = {}
    for name,N in zip(NAMES,(15,16,20,34,56)):
        vals = out[name]
        r = [q(vals[j]) for j in range(N)]
        check(len(vals)==N and sums[name]==(N,sum(r),sum(j*t for j,t in enumerate(r))),
              'decimal checksums '+name)
        # Rational nearest-neighbour test on both sides of each float.
        m = []
        for j,t in enumerate(r):
            f = float(vals[j])
            a = q(f)
            import math
            check(q(math.nextafter(f,-math.inf))+a < 2*t < q(math.nextafter(f,math.inf))+a,
                  'ambiguous binary rounding')
            m.append(a)
        result[name] = m
    return result


def normalized(m):
    # Legendre series in a dense array.
    c = [Q(0)]*(2*len(m)-1)
    c[::2] = [t/(2*m[0]) for t in m]
    p0,p1 = P([1]),X
    p = P([c[0]])
    for n in range(1,len(c)):
        p += c[n]*p1
        p0,p1 = p1, ((2*n+1)*X*p1-n*p0)/(n+1)
    check(intg(p,-1,1)==1 and p(-X)==p,'profile normalisation')
    return c,p


def intg(p,a,b):
    f=p.integral()
    return f(b)-f(a)


def taylor(c):
    # Multiplication by t on the Legendre basis. Kth column corresponds to
    # j_k(x) in the real evaluation of F^(s)(x)/s!.
    n = len(c)+ORDER-1
    rows = []
    for s in range(ORDER):
        row = [Q(0)]*n
        nxt = [Q(0)]*(len(c)+1)
        for k,r in enumerate(c):
            if r:
                check((k+s)%2==0,'Taylor parity')
                row[k] = (2*(-1)**((k+s)//2))*r/factorial(s)
                nxt[k+1] += r*(k+1)/(2*k+1)
                if k:
                    nxt[k-1] += r*k/(2*k+1)
        rows.append(row)
        c = nxt
    return arb_mat(rows)


def realjet(x, matrix):
    s,c = x.sin_cos()
    inv = 1/x
    seq = [s*inv,(s*inv-c)*inv]
    for n in range(1,matrix.ncols()-1):
        seq.append((2*n+1)*inv*seq[-1]-seq[-2])
    return (matrix*arb_mat(len(seq),1,seq)).entries()


def strip(c,p,delta,cap):
    # F = int exp(i z t) p(t) dt. Work on one closed strip, including its
    # infinite end. The truncation uses |Im z|, not the real cell radius.
    root = A(TH).sqrt()
    dc = root.cos()**2
    ymax = A(ALPHA)
    w = p
    weights = []
    while w:
        weights.append(abs(w(1)))
        w = w.derivative()
    ep = arb_poly([0]+weights)
    end = Q(128)
    while True:
        tail = dc*(2*ymax.exp()*ep(A(1/end)))**2
        if tail < cap:
            break
        end *= 2
        check(end<=8192, 'tail did not close')
    rem = (2*A(intg(p*p,-1,1))).sqrt()*ymax.exp()/factorial(ORDER)
    matrix = taylor(c)
    todo = [(delta,end,0)]
    count,depth,maximum = 0,0,tail
    while todo:
        a,b,i = todo.pop()
        center,h = (a+b)/2,(b-a)/2
        if h<=2:
            right = root*b/delta
            d = dc - right.cos()**2 if right < A.pi()/2 else dc
            jet = realjet(A(center),matrix)
            g = arb_poly([abs(t) for t in jet])
            radius = A(h)+ymax
            # Even/odd powers of the imaginary increment.
            bound = ((g(radius)**2+g(A(h)-ymax)**2)/2).sqrt()+rem*radius**ORDER
            cost = d*bound**2
            if cost < cap:
                maximum = maximum.max(cost)
                count += 1
                depth = max(depth,i)
                continue
        if i>=30:
            raise ArithmeticError('strip cap not certified')
        todo.extend(((center,b,i+1),(a,center,i+1)))
    return int(end),count,depth,maximum


def beta_product(u,v):
    # int_0^1 u(ty) v((1-t)y) dt
    def fact(f):
        return P([a*factorial(j) for j,a in enumerate(f.coeffs())])
    product = fact(u)*fact(v)
    return P([a/factorial(j+1) for j,a in enumerate(product.coeffs())])


def convolutions(p):
    u = P([1,-2])
    f = p(u)
    r = [beta_product(f*u**j, f) for j in range(14)]
    b = P([a/(i+1) for i,a in enumerate((f*f).coeffs())])
    # K(v) on [0,2].
    k = (2-X)*r[0](1-X/2)
    check(intg(k,0,2)==Q(1,2) and k(0)==intg(p*p,-1,1),'convolution identities')
    return k,r,b


def positive(h):
    # Test the coefficients of (1+t)^n h(1/(1+t)), clearing positive
    # denominators. Children use integer substitutions x/2 and (1+x)/2.
    shift = ZP([1,1])
    todo = [(h.numer(),0)]
    depth = leaves = 0
    while todo:
        g,j = todo.pop()
        n = g.degree()
        check(n>=0 and g[0]>0 and g(1)>0,'tilted sign at endpoint')
        values = ZP(g.coeffs()[::-1])(shift)
        if values.degree()==n and all(t>0 for t in values.coeffs()):
            leaves+=1
            depth=max(depth,j)
            continue
        check(j<30,'sign depth')
        a = ZP([t<<(n-i) for i,t in enumerate(g.coeffs())])
        todo.extend(((a,j+1),(a(shift),j+1)))
    return leaves,depth


def signs(r,b):
    # Bernstein in beta over [0,0.22], with no cuts in beta.
    g = 2*ALPHA
    eps = 2*g**14/factorial(14)
    v = [r[j]*g**j/(factorial(j)*comb(13,j)) for j in range(14)]
    tests = [r[0]]
    for l in range(14):
        f = sum(comb(l,j)*v[j] for j in range(l+1))
        tests += [f-eps*b,Q(13,10)*r[0]-f-eps*b]
    info = [positive(h) for h in tests]
    return sum(a for a,d in info),max(d for a,d in info)


def absolute(p):
    # Integral of |p|. For uncovered cells integrate the sum of absolute
    # Bernstein terms, not a floating bound for a zero.
    shift = ZP([1,1])
    n = p.degree()
    binom = [comb(n,i) for i in range(n+1)]
    todo = [(p.numer(),0)]
    tot = Q(0)
    while todo:
        g,j = todo.pop()
        co = ZP(g.coeffs()[::-1])(shift).coeffs()
        if j==20 or all(t>=0 for t in co) or all(t<=0 for t in co):
            tot += sum(Q(abs(t),b) for t,b in zip(co,binom))/(1<<(j*(n+1)))
        else:
            a = ZP([t<<(n-i) for i,t in enumerate(g.coeffs())])
            todo.extend(((a,j+1),(a(shift),j+1)))
    return 2*tot/(p.denom()*(n+1))


def texnum(s):
    f = s.replace('$','').strip()
    if f==r'\Vs':
        return VS
    if f==r'\Vo':
        return q('1.63e-5')
    return q(re.sub(r'\\cdot10\^\{([+-]?\d+)\}',r'e\1',f))


def number_row(source,key):
    fields, = [line.removesuffix(r'\\').split('&')[1:] for line in source.splitlines()
               if line.startswith(key+' & ')]
    numbers = []
    for field in fields:
        t = field.strip().strip('$')
        if t.startswith('['):
            numbers.extend(texnum(z) for z in t[1:-1].replace('\\,','').replace('\\ ','').split(','))
        else:
            numbers.append(texnum(t))
    return numbers


def tails(K,delta):
    b = q('0.1601971605')
    r0 = q('0.042642202')
    check(b-Q(1,20)-q('0.067554958')>r0,'cut for tail')
    a = (b-Q(1,10))/RHO
    nodes = [a+(2-a)*j/64 for j in range(65)]
    F = K.integral()
    vals = list(map(F,nodes))
    tK = 2*sum((v-u)/(b-RHO*z)**2 for u,v,z in zip(vals,vals[1:],nodes[1:]))
    G = (X*K).integral()
    # With y = r0 / delta_width, E(S-r0)_+/V is a polynomial on
    # r0/.055 <= y <= 2. Zero to the right of that interval.
    L = delta**2/(TH*r0)*X*(G(2)-G-X*(F(2)-F))
    start = r0/RHO
    tE = L(start)
    diff = (tE-L)(start+(2-start)*X)
    check(diff[0]==0,'tail at start')
    positive(P(diff.coeffs()[1:]))
    return tK,tE,L


def bounds(i,p,K,cap,row,erow,grow):
    d = D[i]
    p2 = 2*d**2*intg(p*X**2,-1,1)
    moments = [2*intg(K*X**j,0,2) for j in range(5)]
    check(moments[0]==1 and moments[2]*d**2==p2 and
          moments[4]==2*intg(p*X**4,-1,1)+6*intg(p*X**2,-1,1)**2,
          'second and fourth moments')
    c4 = d**4*moments[4]/TH**2
    tail = 2*intg(K,q('0.0602')/RHO,2)
    lo,hi,scale,pupper,es4,ptail,leak = row
    eD,degree,a,b,al,be,ec4,maximum,count,cells = erow
    check(a<=lo<hi<=b and d==scale==eD and degree==p.degree() and
          0<=al and al**2<=16*d**2*a/TH<=16*d**2*b/TH<=be**2 and be<=2*ALPHA,
          'parameter interval')
    check(pupper-q('.00001')<p2<=pupper and c4<=ec4 and c4*hi<=es4 and tail<=ptail,
          'table of moments')
    price = q('.6303')*q('.8833')*cap
    check(cap<=maximum and price<=leak*lo and
          price<=a*q(('.0938','.0718','.0976','.0982','.0996')[i]),'leakage quotient')
    mass = absolute(p)
    tK,tE,L = tails(K,d)
    check(grow[:3]==[d,pupper,ec4] and
          all(v<=u for v,u in zip((mass,moments[1],moments[3],tK,tE),grow[3:],strict=True)),
          ('Legendre tail or moment',NAMES[i],*[float(v) for v in (mass,moments[1],moments[3],tK,tE)]))
    return p2


def controls(source,m):
    def reject(f,cause):
        try:
            f()
        except ArithmeticError as e:
            check(str(e)==cause,('unintended rejection',e))
        else:
            raise ArithmeticError('accepted '+cause)
        print('REJECT',cause)
    reject(lambda:coefficients(source.replace('1.2716159471765338','1.2716159471765339',1)),
           'decimal checksums A')
    reject(lambda:positive((2*X-1)**2-Q(1,64)),
           'tilted sign at endpoint')
    c,p=normalized(m['G80c'])
    reject(lambda:strip(c,p,D[-1],q('4.0e-10')),'strip cap not certified')
    reject(lambda:strip(c,p,D[-1],Q(0)),'tail did not close')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--one',choices=NAMES)
    parser.add_argument('--work',type=Path)
    parser.add_argument('--controls',action='store_true')
    parser.add_argument('--paper',action='store_true',help='check from the printed profiles alone')
    opt = parser.parse_args()
    check(not (opt.paper and opt.work),'--paper uses no archive')
    ctx.prec = 320
    table = (PAPER/'E-kernels.tex').read_text()
    m = coefficients(table)
    sect = (PAPER/'06-kernels.tex').read_text()
    gtex = (PAPER/'G-cluster.tex').read_text().split(r'\label{tab:cluster-legendre}')[0].rsplit(r'\midrule',1)[1]
    data = (opt.work/'tree' if opt.work else ROOT/'certificates')/'data'
    rows = [number_row(sect,'Legendre '+name) for name in NAMES]
    check(rows[-1][0]==VS and rows[0][1]==q('1.63e-5')
          and all(a[0]==b[1] for a,b in zip(rows,rows[1:])),'adjoining variance intervals')
    total=0
    for k,name in enumerate(NAMES):
        if opt.one and opt.one!=name:
            continue
        if not opt.paper:
            r = json.loads((data/'filtA'/f'cert_{name}.json').read_text())
            check(m[name]==[q(float(t)) for t in np.load(data.parent/r['file'],allow_pickle=False)],
                  'profile mismatch '+name)
        c,p = normalized(m[name])
        K,rn,b=convolutions(p)
        cap=q(CAPS[k])
        erow = number_row(table.split(r'\label{tab:kernels-legendre}')[0].rsplit(r'\midrule',1)[1],name)
        grow = number_row(gtex,name)
        p2 = bounds(k,p,K,cap,rows[k],erow,grow)
        check((r'\tfrac{%d}{%d}'%(p2.p,p2.q)) in table,'second moment '+name)
        if not opt.paper:
            check(Q(r['p2_exact'])==p2 and Q(r['c'])==D[k] and r['name']==name,'data for '+name)
            check(len(r['leak'])==erow[-2] and sum(t['cells'] for t in r['leak'])==erow[-1]
                  and all(cap<q(x['sup_cert']) for x in r['leak']),'stored caps')
            total+=len(r['leak'])
        info=signs(rn,b)
        end,count,depth,peak=strip(c,p,D[k],cap)
        print(name,'signs',info,'strip',end,count,depth,peak.str(10),'cap',CAPS[k],flush=True)
    if opt.controls:
        controls(table,m)
    if not opt.one and opt.paper:
        print('LEGENDRE PAPER PASS 141 coefficients 145 signs 5 strips, Tables 6 E G')
    elif not opt.one:
        check(total==47,'leakage inventory')
        print('LEGENDRE OK 141 coefficients 145 signs 5 strips 47 caps, Tables 6 E G')


if __name__=='__main__':
    main()
