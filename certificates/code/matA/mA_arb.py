# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_arb.py -- arb (python-flint ball arithmetic) building blocks for the rigorous Galerkin data of inequality (C).

Everything here is an enclosure: polynomial pieces are exact (refaudit approx.json, my Y~), exponentials are Taylor polynomials with an explicit
remainder added as a ball radius, integrals of polynomials are exact.  Notation ([matA-01] section 2):
  aligned grid  t=(1-b~)/N, nodes E_j=b~+jt, j=-J..N+J, J=ceil(0.055/t);  I'=[E_-J,E_{N+J}] contains I=[b*-.055,1.055]
  sig_lam[f](s) = (2/lam) int_{-t}^{t} f(s+u) sinh(lam(t-|u|)/2) du ;  sig_0[f](s) = int_{-t}^{t} f(s+u)(t-|u|) du
"""
import sys, json, math
sys.path.insert(0, 'code/refaudit')
sys.path.insert(0, 'code/matA')
from flint import arb, arb_poly, fmpq, fmpz, ctx
from core import PW, up, fl
from data import load
OUT = 'data/matA/'
ctx.prec = 160
TAY = 12                                         # Taylor degree for exp/sinh on intervals of length <= 2t

def Q(x):
    """exact rational of a decimal string or float"""
    if isinstance(x, str):
        neg = x.startswith('-'); s = x.lstrip('-'); i, _, f = s.partition('.'); q = fmpq(int(i + f), 10**len(f)); return -q if neg else q
    return fmpq(*float(x).as_integer_ratio())

LAM = fmpq(4); L0 = Q('0.055'); V0 = Q('0.0000163'); THETA = Q('0.95'); DL = Q('0.055')

class Ref:
    """refaudit approximants (exact rational partition) + my Y~ + constants as balls"""
    def __init__(s):
        D = load(); s.D = D; s.b = D.b; s.a = D.a; s.P = D.P; s.one = fmpq(1)
        J = json.load(open('data/refaudit/ref.json'))
        s.m = arb(J['constants']['m']) + arb(0, 1e-40)                   # m*, error < 3.2e-43 (refaudit)
        s.h, s.w, s.p = D.h, D.w, D.p
        Y = json.load(open(OUT + 'Y.json')); assert [[int(x.p), int(x.q)] for x in D.P] == Y['breaks']
        polys = []
        for c in Y['cheb']:
            T = [arb_poly([1]), arb_poly([0, 1])]; z = arb_poly([0, 1])
            while len(T) < len(c): T.append(2 * z * T[-1] - T[-2])
            pol = arb_poly([0])
            for ck, Tk in zip(c, T): pol += Tk * arb(fmpq(*float(ck).as_integer_ratio()))
            polys.append(pol)
        s.Y = PW(D.P, polys); s.dY = Y['dY']
        s.wb = s.w.at(s.b)                                               # w~(b~+)
        s.hp = s.h.der(); s.wp = s.w.der()                               # derivatives (piecewise)

def expoly(c, x0, deg=TAY, d=None):
    """e^{c (x0+v)} as (arb_poly in v, valid for |v|<=d): Taylor + remainder ball on the constant term"""
    e0 = (arb(c) * arb(x0)).exp(); co = [e0]
    for k in range(1, deg + 1): co.append(co[-1] * arb(c) / k)
    pol = arb_poly(co)
    if d is not None:
        z = abs(float(c) * float(d)); rem = z**(deg + 1) / math.factorial(deg + 1) * math.exp(z) * float(up(e0)) * 1.0001
        pol = arb_poly([co[0] + arb(0, rem)] + co[1:])
    return pol

def pieces_in(F, lo, hi):
    """sub-intervals [x1,x2] of [lo,hi] cut by the breaks of the PW F, with the piece index (None where F=0)"""
    pts = [lo] + [q for q in F.P if lo < q < hi] + [hi]; out = []
    for x1, x2 in zip(pts[:-1], pts[1:]):
        i = F.piece((x1 + x2) / 2) if F.P[0] <= (x1 + x2) / 2 <= F.P[-1] else None
        out.append((x1, x2, i))
    return out

def poly_v(F, i, x0):
    """polynomial in v=x-x0 equal to piece i of F"""
    return F.f[i](arb_poly([arb((x0 - F.c[i]) / F.r[i]), arb(1 / F.r[i])]))

def integ(pol, v1, v2):
    I = pol.integral(); return I(arb(v2)) - I(arb(v1))

def moments(F, x0, t, M, extra=None):
    """mu^m = int_{x0}^{x0+t} F(x) (x-x0)^m dx, m=0..M ; extra(x0,x1,x2)-> optional polynomial factor in v"""
    mu = [arb(0)] * (M + 1)
    for x1, x2, i in pieces_in(F, x0, x0 + t):
        if i is None: continue
        P = poly_v(F, i, x0)
        if extra is not None: P = P * extra
        for mm in range(M + 1):
            mu[mm] += integ(P * arb_poly([0] * mm + [1]), x1 - x0, x2 - x0)
    return mu

def sinh_coeffs(lam, K=TAY):
    """(2/lam) sinh(lam y/2) = sum_{k odd} (lam/2)^{k-1} y^k/k!  (lam=0: y) ; returns coefficient list in y and remainder factor"""
    co = [arb(0)] * (K + 1)
    for k in range(1, K + 1, 2): co[k] = arb(fmpq(lam) / 2)**(k - 1) / math.factorial(k) if lam != 0 else (arb(1) if k == 1 else arb(0))
    return co

def sig_from_moments(muL, muR, t, lam, supf):
    """left half (cell [s-t,s], moments in (x-(s-t))^m): weight in y=x-(s-t) ; right half (cell [s,s+t], moments in (x-s)^m): y=t-(x-s).
    supf = an upper bound of sup|f| on [s-t,s+t] (only for the truncation remainder of the sinh series)"""
    co = sinh_coeffs(lam); K = len(co) - 1; tot = arb(0); ta = arb(t)
    for k in range(1, K + 1):
        if co[k] == 0: continue
        tot += co[k] * muL[k]
        for mm in range(k + 1): tot += co[k] * math.comb(k, mm) * ta**(k - mm) * (-1)**mm * muR[mm]      # (t-v)^k
    if lam != 0:
        z = float(lam) / 2 * float(t); kk = K + 1 if (K + 1) % 2 == 1 else K + 2
        rem = (2 / float(lam)) * z**kk / math.factorial(kk) * math.cosh(z) * 1.0001 * (2 / float(lam)) ** 0
        tot += arb(0, rem * supf * 2 * float(t))
    return tot

class Grid:
    def __init__(s, R, N):
        s.N = N; s.t = (1 - R.b) / N; s.J = int(math.ceil(float(DL / s.t) - 1e-12))
        while s.J * s.t <= DL: s.J += 1
        assert s.J * s.t - DL > fmpq(1, 10**30)
        s.E = [R.b + j * s.t for j in range(-s.J, N + s.J + 1)]; s.n = len(s.E) - 1
        s.c0 = s.E[0] + s.t / 2
