#!/usr/bin/env python3
"""Independent exact-arithmetic check of the fixed reference in Appendix A.

The only data are the rational coefficients in approx.json. No other checker,
output table, floating-point bound or stored inverse is read. NumPy only guesses
inverse entries. Tests use integer, rational and rational polynomial arithmetic.
Coordinates are X = S*x, so all knots are integers. Endpoints of the pieces are
taken on the right, except the final endpoint. Bounds cover both one-sided values.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import comb, factorial
from pathlib import Path
import sys
import time

from flint import fmpq as Q, fmpq_poly as P, fmpz_mat as ZM

S = 10**45
HERE = Path(__file__).resolve().parent
# The fixed profile has its own signed tangent constraint. The second,
# independently certified profile in certificates/data need not have this moment.
DATA = HERE / 'candidates/fixed/refaudit/approx.json'
ZERO = P()


def dec(x):
    if isinstance(x,Q):
        return x
    f = Fraction(str(x))
    return Q(f.numerator, f.denominator)


def need(predicate, message):
    if not predicate:
        raise ValueError(message)


def ceiling(q, d=12):
    """Round upward on a decimal grid, including for negative numbers."""
    return Q((q * 10**d).ceil(), 10**d)


def say(q, d=10):
    """Diagnostic output. Scientific notation rounded away from zero."""
    if not q:
        return '0'
    if q < 0:
        return '-' + say(-q, d)
    e = 0
    while q >= 10:
        q, e = q/10, e+1
    while q < 1:
        q, e = q*10, e-1
    t = str(int((q*10**d).ceil()))
    return t[:-d]+'.'+t[-d:]+'e'+str(e)


def bound(x, t, name):
    need(x <= dec(t), f'{name}: {say(x, 15)} exceeds {t}')
    return x


def pieces(knots, f):
    need(len(f) + 1 == len(knots) and all(l < r for l,r in zip(knots,knots[1:])), 'partition')
    return [(l, r, p) for l,r,p in zip(knots, knots[1:], f)]


def load(path):
    data = json.loads(path.read_text(encoding='ascii'))
    a, b = dec(data['a']), dec(data['b'])
    need(a == dec('0.6266007736100923862551236322077038007956727214800062929') and
         b == dec('0.160197160517235491630022977709940886996095991'), 'centres')
    z = [Q(int(p), int(q)) for p,q in data['breaks']]
    need(z == [b, 1-5*b, 8*b-1, 2*b, 1-4*b, 3*b, 1-3*b, 4*b, 1-2*b, 2-8*b, 5*b,
               1-b, 6*b, 1], 'knots')
    knots = [int(x*S) for x in z]
    need(all(x*S == k for x,k in zip(z,knots)), 'nonintegral scaled node')

    def make(key):
        polynomials = []
        need(len(data[key]) == len(knots)-1, 'piece count')
        for c, l, r in zip(data[key],knots,knots[1:]):
            need(len(c) == 28 and all(isinstance(t,str) for t in c), 'input coefficients')
            q = P([dec(t) for t in c])
            if l >= S-knots[0] and key in ('h', 'p'):
                q = P([1/a if key == 'h' else -1/a**2])
            polynomials.append(q(P([Q(-l-r,r-l),Q(2,r-l)])))
        return pieces(knots,polynomials)

    return a, b, make('h'), make('w'), make('p')


def poly(f, x):
    for l,r,p in f:
        if l <= x < r:
            return p
    if f and x == f[-1][1]:
        return f[-1][2]
    return ZERO


def value(f, x):
    return poly(f, x)(x)


def refine(lo, hi, *functions):
    z = {lo,hi}
    for f in functions:
        z.update(x for l,r,_ in f for x in (l,r) if lo < x < hi)
    z = sorted(z)
    for l,r in zip(z,z[1:]):
        yield l,r,[poly(f,Q(l+r,2)) for f in functions]


def deriv(f):
    return [(l,r,p.derivative()*S) for l,r,p in f]


def integral(f):
    s = Q(0)
    for l,r,p in f:
        a = p.integral()
        s += a(r)-a(l)
    return s/S


def inner(f,g):
    return integral([(l,r,p*q) for l,r,(p,q) in refine(max(f[0][0],g[0][0]),
                     min(f[-1][1],g[-1][1]),f,g)])


def jet(f, sign):
    """At each knot store the jump in the kth derivative times sign**k."""
    z = defaultdict(P)
    for l,r,p in f:
        z[l] += p
        z[r] -= p
    return {x: P([t*factorial(i) for i,t in enumerate(p(P([x,sign])).coeffs())])
            for x,p in z.items() if not p.is_zero()}


def corr(f, g, lo, hi):
    """Expand f from the right and g from the left in truncated powers.
    For c in knots(f), d in knots(g), w = t - (d-c), the product integrates
    over d-t < x < c. For w>0 the integral of (c-x)^i (x+t-d)^j is
    w^(i+j+1) i! j! / (i+j+1)!. This proves the event formula below."""
    events = defaultdict(P)
    left, right = jet(f,-1), jet(g,1)
    for c,u in left.items():
        for d,v in right.items():
            if d-c < hi:
                events[d-c] -= u*v
    p, at, out = P(), lo, []
    for x,J in sorted(events.items()):
        if x > at:
            out.append((at,x,p))
            at = x
        local = P([0]+[q/(S*factorial(i+1)) for i,q in enumerate(J.coeffs())])
        p = p + local(P([-x,1]))
    out.append((at,hi,p))
    return out


def cheb(f):
    """Exact Chebyshev coefficient one-norm on each closed piece.

    cos(theta)^k is the real part of the binomial expansion in exp(+-i theta).
    All coefficients of a local polynomial have a common denominator.
    """
    top = Q(0)
    for l,r,p in f:
        y = p(P([Q(l+r,2),Q(r-l,2)]))
        n = max(0,y.degree())
        c = [0]*(n+1)
        for k,t in enumerate(y.numer().coeffs()):
            for j in range(k+1):
                c[abs(k-2*j)] += t * (comb(k,j) << (n-k))
        top = max(top,Q(sum(abs(t) for t in c),y.denom() * (1<<n)))
    return top


def simple_checks():
    one = [(0,S,P([1]))]
    x = [(0,S,P([0,Q(1,S)]))]
    a = corr(one,one,-S,S)
    need(a == [(-S,0,P([1,Q(1,S)])),(0,S,P([1,Q(-1,S)]))], 'triangle')
    # Orientation matters. Test a nonconstant factor on each side.
    need(corr(one,x,0,S) == [(0,S,P([Q(1,2),0,Q(-1,2*S*S)]))], 'rising')
    need(corr(x,one,0,S) == [(0,S,P([Q(1,2),Q(-1,S),Q(1,2*S*S)]))], 'falling')
    need(integral(x) == Q(1,2) and cheb(x) == 1, 'integration and norm')


def first(a,b,h):
    B = int(S*b)
    phi = corr(h,h,0,S)
    r = [(l,r,a*f+g-1) for l,r,(f,g) in refine(B,S,h,phi)]
    need(value(phi,0) == inner(h,h) and value(phi,S) == 0, 'correlation endpoints')
    e1 = bound(cheb(r),'2.2248e-44','first residual')
    print(f'E1 exact rational residual <= {say(e1)}; {len(r)} pieces',flush=True)
    return phi,r


def ranges(f, lower, upper, name, interval=None):
    """Convex hull property of Bernstein coefficients, with exact subdivision."""
    lo, hi = dec(lower), dec(upper)

    def verify(p, depth):
        n = max(0,p.degree())
        t = [c * factorial(i) * factorial(n-i) for i,c in enumerate(p.numer().coeffs())]
        den = p.denom() * factorial(n)
        # b[k] = sum_{i<=k} p[i] binom(k,i)/binom(n,i).
        vals = [sum(comb(k,i)*t[i] for i in range(min(k+1,len(t)))) for k in range(n+1)]
        if lo*den <= min(vals) and max(vals) <= hi*den:
            return
        need(depth > 0 and lo <= p(0) <= hi and lo <= p(1) <= hi, name+' out of range')
        verify(p(P([0,Q(1,2)])),depth-1)
        verify(p(P([Q(1,2),Q(1,2)])),depth-1)

    n = 0
    for l,r,p in f:
        if interval:
            l,r = max(l,interval[0]),min(r,interval[1])
        if l < r:
            verify(p(P([l,r-l])),24)
            n += 1
    need(n > 0, name+' empty range')


def variation(f):
    return sum(abs(p(r)-q(r)) for (_,r,p),(_,_,q) in zip(f,f[1:]))


def residuals(a,b,h,w,p,phi,r1):
    B = int(S*b)
    rev = P([0,-1])
    even = [(-r,-l,q(rev)) for l,r,q in reversed(w)] + w
    Atw = corr(even,h,B,S)
    r3 = [(l,r,a*f+g-1) for l,r,(f,g) in refine(B,S,w,Atw)]
    r4 = [(l,r,a*y+u+v+x) for l,r,(x,y,u,v) in refine(B,S,h,p,corr(h,p,B,S),corr(p,h,B,S))]
    e1, e2, e3 = cheb(r1), abs(value(h,B)), cheb(r3)
    e4, e5 = cheb(r4), abs(1-inner(w,h))
    e1p, e1pp = cheb(deriv(r1)),cheb(deriv(deriv(r1)))
    e3p, e3pp = cheb(deriv(r3)),cheb(deriv(deriv(r3)))
    for i, (x,t) in enumerate(zip((e1,e2,e3,e4,e5,e1p,e1pp,e3p,e3pp),
                              ('2.2248e-44','3.1148e-44','9.3499e-34','2.6261e-43','3.2696e-46',
                               '1.4993e-40','1.3786e-36','6.1304e-30','2.0333e-26'))):
        bound(x,t,'residual '+str(i))
    print('E2, direction, E3 exact rational residuals <=',*(say(x) for x in (e3,e4,e5)),flush=True)
    bound(cheb(deriv(r4)),'1e-36','residual derivative of the direction')
    bound(cheb(deriv(deriv(r4))),'1e-32','second residual derivative of the direction')
    j,jw = variation(h)+e2,variation(w)
    bound(j,'1.4142e-43','jumps h')
    bound(jw,'1.7719e-33','jumps w')
    dh = deriv(h)
    H,L,W,Pm,Lp = map(dec,('1.5959125','3.4543088','1.2982751','5.2829045','24.28908'))
    ranges(dh,0,L,'derivative h')
    ranges(h,-H,H,'h')
    ranges(w,'0.1619284',W,'w')
    ranges(p,-Pm,Pm,'p')
    ranges(deriv(p),-Lp,Lp,'derivative p')
    need(value(h,B+2*S//10**6) >= dec('6e-6'),'positivity away from left end')
    # h >= -j by the derivative sign, so |h|-h <= 2j. Variation starts and ends at zero.
    bound(2*(H+j),'3.1918251','variation h')
    H1, W1 = integral(h)+2*j,integral(w)
    bound(H1,'0.9344171','integral |h|')
    bound(W1,'0.7805090','integral |w|')
    need((1-b)*inner(p,p) <= dec('2.4280919')**2,'integral |p|')
    pb = value(p,B)
    nu = -inner(w,p)-inner(w,corr(p,p,B,S))
    need(nu >= dec('2.301765075817') and pb >= dec('5.282904404'),'convexity data')
    exact = a+integral(h)
    bound(abs(exact-dec('1.56101782110329920343813586785035540358191931')),'2e-45','candidate mass')
    # Comparison function and endpoint convention of the fixed window.
    A,C = 1602*S//10**4,8398*S//10**4
    L0 = P([Q(z,1000) for z in [1110,928,-352,-149,50,9]])(P([Q(-3,2),Q(3,S)]))
    f0 = [(0,A,P()), (A,C,L0), (C,S,P([dec('1.5959')]))]
    diff = [(l,r,H0-Z) for l,r,(H0,Z) in refine(0,S,h,f0)]
    ranges(diff,'-0.00044','0.00044','window')
    bound(abs(value(h,C)-L0(C)),'0.00044','window right node')
    print('Bernstein ranges, norms, endpoint values, jumps and window OK',flush=True)
    return [ceiling(q,64) for q in (e1,e2,e3,e4,e5,e1p)],corr(w,h,0,S)


def short_strip(a,b,h,w,p,controls):
    """Fixed left strip, with the original support of the two kernels.
    Only the point-evaluation term uses the right-hand boundary value.
    """
    B = int(S*b)
    left,right = 160103*S//10**6,160297*S//10**6
    even = [(-r,-l,q(P([0,-1]))) for l,r,q in reversed(w)]+w
    primal = corr(h,h,left,B)
    first = [(l,r,x-1) for l,r,x in primal]
    tangent = list(refine(left,B,corr(h,p,left,B),corr(p,h,left,B)))
    transpose = corr(even,h,left,B)
    def candidate(sign):
        return [(l,r,sign*a*value(p,B)+f+g) for l,r,(f,g) in tangent]
    adj = [(l,r,a*value(w,B)+x-1) for l,r,x in transpose]
    direct = [bound(cheb(f),M,name) for f,M,name in (
        (first,'0.000181','left strip first'),
        (candidate(1),'0.00084','left strip tangent'),
        (adj,'0.00012','left strip multiplier'),
        (corr(w,h,left,right),'0.899','edge cross'))]
    if controls:
        reject(lambda: bound(cheb(candidate(-1)),'0.00084','left strip tangent'),
               'left strip tangent')
    ranges(h,'-0.000307','0.000307','boundary h',(B,right))
    ranges(p,'5.28','5.283','boundary p',(B,right))
    need(value(p,B) >= dec('5.2829'),'p at origin')
    d = S//10**6
    ranges(h,'-0.000004','0.000004','narrow strip h',(B,B+d))
    tip = cheb([(l,r,f-1) for l,r,f in corr(h,h,B-d,B)])
    bound(tip,'0.000002','narrow strip first')
    print('Narrow tests OK',say(tip),flush=True)
    print('Fixed strip OK',*(say(x) for x in direct),flush=True)


def cell_tests(b,h,controls):
    """Rows used in Mesh.Tests. Only rational operations on the trial h.
    The two arguments move at most ell+2*d. This includes both edges of
    every subinterval, the zero extension and the special value at one.
    """
    ell = (1-b)/400
    need(ell+dec('0.0002') < b,'negative difference samples')
    def oscillation(x,r):
        z = x*S
        v = value(h,z)
        left,right = z-r*S,z+r*S
        q = max(abs(value(h,k)-v) for k in (left,right))
        for l,t,(f,) in refine(left,right,h):
            q0 = (f-v)(P([(l+t)/2,(t-l)/2]))
            q = max(q,sum(abs(u) for u in q0.coeffs()))
        return ceiling(q,9)
    for d,cap in ((Q(0),'5.86'),(dec('0.0001'),'6.12')):
        D = [oscillation(k*ell,ell+2*d) for k in range(400)]
        A = [oscillation(2*b+k*ell,ell+2*d) for k in range(1,800)]
        need(D[0] == 0,'negative differences')
        for side in ('primal','dual'):
            row = max(sum(A[i:i+400])+sum(D[:i+1] if side=='dual' else D[:400-i])
                      for i in range(400))
            bound(row,cap,'cell oscillations')
            if controls and not d and side=='primal':
                reject(lambda: bound(row,'5.85','cell oscillations'),'cell oscillations')
            print('Cell oscillations OK',side,'d',d,'sum <=',say(row,14),flush=True)


def maxrow(M):
    rows = (sum(abs(M[i,j]) for j in range(M.ncols())) for i in range(M.nrows()))
    return max(rows)


def inverses(a,b,h,controls):
    """Certify both inverses with integer matrix products.

    Let Q0=2^86. M0 and a0 are round-down integer matrices/scalars in units
    1/Q0. Then ||M-M0/Q0|| <= 2n/Q0. The proposed inverse X/Q0 is arbitrary.
    The two products with this numerator and the row bounds are exact.
    """
    import numpy as np
    n, Q0 = 400, 2**86
    eta = (1-b)/n
    diff = [value(h,S*eta*k) for k in range(n)]
    summ = [value(h,S*(2*b+eta*(k+1))) for k in range(2*n-1)]
    # Floor the two summands separately to avoid reconstructing large fractions.
    diff, summ = [[int((Q0*eta*z).floor()) for z in values] for values in (diff,summ)]
    a0 = int((Q0*a).floor())
    M0 = ZM(n,n,[diff[max(j-i,0)] + summ[i+j] for i in range(n) for j in range(n)])
    need(diff[0]==0, 'nonpositive arguments')
    I = ZM(n,n,[int(i==j) for i in range(n) for j in range(n)])
    A0 = M0+a0*I
    Y = np.linalg.inv(np.array([[int(A0[i,j])/Q0 for j in range(n)] for i in range(n)]))
    X = ZM(n,n,[int(round(x*Q0)) for x in Y.flat])
    del Y
    # Each entry has TWO floor errors, each less than one unit.
    slack = Q(2*n,Q0)
    nom = I*(Q0**2)
    def defect(M,XX):
        E = nom-XX*(M+a0*I)
        nx = Q(maxrow(XX),Q0)
        e = Q(maxrow(E),Q0**2) + nx*(slack+Q(1,Q0))
        need(e < dec('1e-13'), 'inverse proposal failed integer defect test')
        return e,nx

    if controls:
        corrupt = ZM(X)
        corrupt[0,0] += Q0
        reject(lambda: defect(M0,corrupt),'inverse proposal failed integer defect test')
    result = []
    for M,XX in ((M0,X),(M0.transpose(),X.transpose())):
        e,nx = defect(M,XX)
        nm = Q(maxrow(M),Q0)+slack
        # W = (M0/Q0)(X/Q0).  The integer defect test above includes
        # the rounding error in both the diagonal and the true matrix.
        # M-W(a+M) = M-M0/Q0 + (M0/Q0) * (I - (X/Q0)(a+M)).
        w0 = Q(maxrow(M*XX),Q0**2)
        wd = '2.769' if not result else '1.6385'
        rate = '6.02' if not result else '4.22'
        bound(w0,wd,'W row')
        bound(slack+nm*e,'0.000001','W defect')
        need(1+dec(wd) <= (a-dec('0.000001'))*dec(rate),'W allowance')
        print('Finite matrix witness OK',say(w0),say(slack+nm*e),flush=True)
        nmi = w0+slack*nx+nm*nx*e/(1-e)
        bound(nmi,'2.7690' if not result else '1.6385','inverse row norm')
        print('integer inverse defect <=',say(e),'row norm <=',say(nmi),flush=True)
        result.append(ceiling((1+nmi)/a,16))
    return result

def newton(d,b,R,err,bd,p0,Ph):
    need(p0>0 and Ph>=p0,'slope direction')
    ra,rh = Q(0),Q(0)
    for _ in range(50):
        q = ra*rh+(1-2*b+2*d)*rh**2
        a1 = (bd+R*(err+q))/p0
        h1 = R*(err+q)+Ph*ra
        if a1<=ra and h1<=rh and 2*R*q<p0*ra and 2*R*q*(1+Ph/p0)<rh:
            return ra,rh
        ra = ceiling(a1*dec('1.0001'),68)
        rh = ceiling((R*(err+q)+Ph*a1)*dec('1.0001'),68)
    raise ValueError('C2 Newton rectangle')


def criterion(a,b,errs,qs,wide):
    D = Q(1,10000 if wide else 1000000)
    rho,ell = 80*D,(1-b)/400
    need(4*D<b and b+D<Q(1,2) and ell+4*D<b and a>rho,'window geometry')
    def at(pair):
        return dec(pair[int(wide)])
    def upper(x,left,right,name):
        return bound(x,at((left,right)),name)
    def lower(x,left,right,name):
        need(x>=at((left,right)),f'{name}: {say(x,16)} below the printed lower bound')
    H,H1,L,T,W,W1,Pm,P1,Lp,j = map(dec,('1.5959125','0.9344171','3.4543088','3.1918251',
                   '1.2982751','0.7805090','5.2829045','2.4280919','24.28908','1.4142e-43'))
    nu,pb,wmin = map(dec,('2.301765075817','5.282904404','0.1619284'))
    cp,sm,sp,U = local_bounds(wide)
    e1,e2,e3,e4,e5,e1p = errs
    need(H<=2/a and e2<=2*T and min(errs)>0,'size assumptions')
    chi = (1-b+D)*(Q(3,2)*L*(ell+D)+2*rho+4*L*D+2*j)+(1/a+rho)*(ell+4*D)+4*D/a
    need(max(qs)*(chi+rho)<1,'C1 Neumann')
    R,Rt = [ceiling(q/(1-q*(chi+rho)),14) for q in qs]
    upper(R,'6.51373','7.72599','inverse')
    upper(Rt,'4.44929','4.98339','adjoint inverse')
    res = e1+(1+a)*e2+max(D*sp,H*(cp*D**2/2+e2*D))
    bd = e2+cp*D
    gp = D*Pm*(H+2*T)+D**2*Pm*cp
    Pe = R*(e4+e2+gp)
    p0,Ph = pb-D*Lp-Pe,Pm+Pe
    lower(p0,'5.2826','5.2479','p0')
    upper(Ph,'5.2832','5.3155','Ph')
    if wide:
        # Constants in Stationary.Trial (the trial polynomial is clipped at s).
        need(res <= dec('0.000192') and bd <= dec('0.000307') and
             bd+dec('0.00044') <= dec('0.00075') and abs(a-dec('0.6266')) <= dec('1e-6'),
             'Trial model and residuals')
        R0 = dec('7.726')
        test = (e4+e2+gp)*R0
        # The patches used in Responses and Multipliers are extended by their
        # boundary value on the left.  These bounds cover the whole axis.
        need(e4+e2+gp <= dec('0.0043') and pb-D*Lp >= dec('5.28') and
             Pm <= dec('5.3') and P1+D*Pm <= dec('2.431') and
             e3+D*W*(2*H+T) <= dec('0.00084') and W <= dec('1.3') and
             wmin >= dec('0.16') and U <= dec('0.899') and
             H <= dec('1.6') and Rt <= dec('4.984'), 'Arc patches')
        need(R<=R0 and pb-D*Lp-test>=dec('5.24') and Pm+test<=dec('5.32'),
             'Trial response')
        print('Trial OK on the printed axis',flush=True)
    else:
        R0 = dec('6.514')
        need(R<=R0 and pb-R0*e4>=dec('5.282') and Pm+R0*e4<=dec('5.284') and
             e1<=dec('2.225e-44') and e2<=dec('3.115e-44') and e4<=dec('2.63e-43'),
             'Central linear inequalities')
    ra,rh = newton(D,b,R,res,bd,p0,Ph)
    ra0,rh0 = newton(0,b,R,e1,e2,pb-R*e4,Pm+R*e4)
    Rh = rh+bd
    need(0<ra0<=ra<=rho and 0<rh0<=rh<=Rh<=rho,'C2 nesting and range')
    upper(ra,'2.9470e-6','3.5465e-4','ra')
    upper(Rh,'3.1137e-5','3.7463e-3','Rh')
    am = a-ra
    den = 1-Rh/am-D*(H+Rh)/am
    need(den>0,'C3 denominator')
    Et = (Rh+j+(2*Rh*T+ra*L+e1p)/am+D*(L+(H+Rh)*T/am))/den
    Ep = Rh*(2*T+Et)
    c1,c2 = (sm-Ep)/(a+ra),(sp+Ep)/am
    upper(Et,'3.7621e-4','4.5333e-2','Et')
    lower(c1,'3.0621','3.0218','c1')
    upper(c2,'3.0629','3.1038','c2')
    def dual(da,dh,db):
        return Rt*(e3+da*W+2*dh*(W1+db*W)+db*W*(2*H+T))
    rw = dual(ra,Rh,D)
    rU = rw*(H1+Rh)+(W1+D*W)*Rh+D*W*H
    need(rw<wmin and rU<1-U,'C4')
    upper(rw,'2.7016e-4','3.5572e-2','rw')
    lower(1-U-rU,'0.1011','0.0648','dual margin')
    P1d = P1+D*Pm
    Cg = c2*(H+2*Rh)
    Pc = R*(e4+e2+gp+Rh*(1+2*P1d)+ra*Pm)
    need(c1>2*R*Cg*D,'C3')
    Ga = (Pm+Pc)/(c1-2*R*Cg*D)
    Z = (Pc+2*R*Cg*Ga*D)*(1-b+D)+2*D*(c2*Ga+Pm)
    Wd = W+rw
    cv = nu-rw*(P1d+P1d**2/2)-4*D*Wd*Pm*(1+P1d)-Wd*(Z*(1+P1d)+Z**2/2)
    upper(Cg,'4.8883','4.9767','Cg')
    upper(Pc,'1.5638e-3','0.21658','Pc')
    upper(Ga,'1.7258','1.8246','Gamma')
    upper(Z,'1.4267e-3','0.19588','Z')
    lower(pb-D*Lp-Pc,'5.2813','5.0639','C5 slope')
    lower(cv,'2.2938','1.1794','C5 convexity')
    G = e5+dual(ra0,rh0,0)*(H1+rh0)+W1*rh0
    da = G/(2*cv)
    need(da<D/Ga,'C6')
    Ea,Eb = ra0+da,Ga*da
    Eh = rh0+max((Pm+Pc)*da+R*Cg*Eb**2,c2*Eb)
    Ew = dual(Ea,Eh,Eb)
    Em = ra0+(1-b)*rh0+G**2/(4*cv)
    need(p0+Ph>=1,'uniqueness scale')
    uniq = 4*R*(1-b+D)*dec('0.018')*(1+Ph/p0)
    bound(uniq,'0.9405','uniqueness')
    if wide:
        need(b-D<=dec('0.160103') and dec('0.160297')<=b+D,'wide inclusion')
        need(abs(a-dec('0.6266'))+max(ra,dec('0.017'))<dec('0.018')
             and max(Rh,dec('0.017'))+dec('0.00044')<dec('0.018'),'uniqueness rectangle')
        need(abs(a-dec('0.6266'))+ra<=dec('0.017') and Rh+dec('0.00044')<=dec('0.017'),
             'family inside the window')
        need(dec('0.160103')<b-Eb and b+Eb<dec('0.160297'),'root inside the window')
    else:
        for name,x,t in zip(('Ea','Eb','Eh','Ew','Em','G'),(Ea,Eb,Eh,Ew,Em,G),
                             ('8.47303e-34','1.46225e-33','4.47864e-33','9.40798e-32','3.03e-43','3.89e-33')):
            bound(x,t,name)
        need(da<=dec('8.5e-34') and D/Ga>=dec('5.79e-7'),'narrow intermediate value')
        need(chi<dec('0.013') and max(res,bd)<dec('0.000004') and max(ra,rh)<dec('0.001'),
             'power series assumptions')
        print('exact reference radii <=',*(say(x) for x in (Ea,Eb,Eh,Ew,Em)),flush=True)
    print(f'C1-C6 OK d={D} inverse <= {say(R)}, adjoint <= {say(Rt)}, '
          f'unique factor <= {say(uniq)}, curvature >= {at(("2.2938","1.1794"))}',flush=True)


def local_bounds(wide):
    return [dec(z) for z in (('3.0630464','1.9186338','1.9196436','0.8986574') if wide
                             else ('3.0625146','1.9189672','1.9189774','0.8985368'))]


_rejections = []

def reject(action, expected):
    try:
        action()
    except ValueError as exc:
        need(str(exc).split(':',1)[0] == expected, f'{expected}: wrong failure: {exc}')
        _rejections.append(expected)
        print('REJECT',expected,flush=True)
        return
    raise ValueError(f'{expected}: mutation accepted')


def tangent(p):
    # This is sensitive to the sign of 1 + integral(p). No bisection,
    # stationary point or approximate dual multiplier enters this test.
    residual = 1+integral(p)
    bound(abs(residual+dec('7.02333e-40')),'1e-45','signed tangent moment')
    print('Tangent OK 1+int p =',say(residual,15),flush=True)


def complete(a,b,h,w,p,phi,r1,controls):
    errs,U = residuals(a,b,h,w,p,phi,r1)
    tangent(p)
    short_strip(a,b,h,w,p,controls)
    cell_tests(b,h,controls)
    qs = inverses(a,b,h,controls)
    if controls:
        bad = [(l,r,f+dec('1e-12') if i==3 else f) for i,(l,r,f) in enumerate(h)]
        reject(lambda: first(a,b,bad),'first residual')
        reverse = [(l,r,-z) for l,r,z in p]
        reject(lambda: residuals(a,b,h,w,reverse,phi,r1),'residual 3')
        delta = dec('1.5e-39')/(1-b)
        reject(lambda: tangent([(l,r,z+delta) for l,r,z in p]),'signed tangent moment')
        reject(lambda: criterion(a,b,errs,[Q(1000),qs[1]],True),'C1 Neumann')
        reject(lambda: newton(0,b,qs[0],errs[0],errs[1],Q(-1),Q(1)),'slope direction')
    m0 = a+integral(h)
    B = int(S*b)
    # The reference theorem, including decimal rounding. Recheck these against the literal
    # published radii, slightly larger than the rational results below.
    need(abs(a-dec('0.6266007736100923862551236322077038'))+dec('8.48e-34')<dec('8.5e-34'),
         'rounded a')
    need(abs(b-dec('0.160197160517235491630022977709941'))+dec('1.47e-33')<dec('1.6e-33'),
         'rounded b')
    M = dec('1.5610178211032992034381358678503554035819193')
    Sq = dec('2.43677663780209183593473984689836487345132')
    for end in (m0-dec('3.03e-43'),m0+dec('3.03e-43')):
        need(end>0 and abs(end-M)<dec('3.2e-43') and abs(end**2-Sq)<dec('1.3e-42'),
             'rounded mass or square')
    # Keep one more figure for the independent, slightly wider Lean interval.
    mid = dec('1.56101782110329920343813586785035540358191931')
    for end in (mid-dec('3.07e-43'),mid+dec('3.07e-43')):
        need(end>0 and abs(end-M)<dec('3.2e-43') and abs(end**2-Sq)<dec('1.295e-42'),
             'extra digit when squaring')
    need(abs((M-dec('3.2e-43'))**2-Sq)>dec('1.3e-42'),'rounding witness')
    for wide in (False,True):
        T = S//(10000 if wide else 1000000)
        need(h[0][1]>B+2*T and p[0][1]>B+2*T,'first interval')
        cp,sm,sp,top = local_bounds(wide)
        ranges(deriv(h),0,cp,'endpoint derivative',(B,B+T))
        ranges(deriv(phi),-sp,-sm,'correlation slope',(B-T,B+2*T))
        ranges(U,-2,top,'U near endpoint',(B-T,B+T))
        criterion(a,b,errs,qs,wide)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data',type=Path,default=DATA)
    parser.add_argument('--smoke',action='store_true')
    parser.add_argument('--controls',action='store_true',help='also require all eight specified rejections')
    args = parser.parse_args()
    if args.smoke and args.controls:
        parser.error('controls require the complete check')
    start = time.monotonic()
    simple_checks()
    a,b,h,w,p = load(args.data)
    phi,r1 = first(a,b,h)
    if args.smoke:
        print('SMOKE OK')
        return
    _rejections.clear()
    complete(a,b,h,w,p,phi,r1,args.controls)
    required = ['left strip tangent', 'cell oscillations', 'inverse proposal failed integer defect test',
                'first residual', 'residual 3', 'signed tangent moment', 'C1 Neumann', 'slope direction']
    need(_rejections == (required if args.controls else []), 'reference control inventory')
    print(f'REFERENCE OK controls={len(_rejections)} elapsed={time.monotonic()-start:.2f} s')


if __name__ == '__main__':
    try:
        main()
    except (ValueError,TypeError,ArithmeticError,OSError) as exc:
        sys.exit('REFERENCE FAIL '+str(exc))
