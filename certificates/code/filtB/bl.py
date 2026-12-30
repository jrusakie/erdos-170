# Erdos Problem 170, certificate package.  Piece filtB: Section 6 and Appendix E; verify.py group(s): kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""bl.py — rigorous evaluation of band-limited functions  G_p(x) = (1/pi) int_0^1 p(s) cos(s x) ds  (p polynomial with rational coefficients)
and of their derivatives G_p^(n)(x) = (1/pi) int_0^1 s^n p(s) cos^(n)(s x) ds, in arb ball arithmetic, plus real-axis envelopes (upper bounds) of
sup_{|x| >= R} |G_p^(n)(x)|.  M1inf = G_f (f = (1-s)^3 q), Fej = G_{1-s}."""
import math
import numpy as np
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 128
PI = arb.pi()
def A(fr): return arb(fr.numerator) / arb(fr.denominator)
def pder(p): return [i * p[i] for i in range(1, len(p))]
def pval(p, s): return sum(c * s**i for i, c in enumerate(p))
def shift(p, n): return [Fr(0)] * n + list(p)          # s^n p(s)
MI = {0: (1, 0), 1: (0, -1), 2: (-1, 0), 3: (0, 1)}      # (-i)^m, m mod 4
def absint(p, n=4000):
    """rigorous upper bound of int_0^1 |p|"""
    tot = 0.0; pa = [A(c) for c in p]
    for i in range(n):
        b = arb(2 * i + 1) / (2 * n) + arb(0, 0.5 / n); v = arb(0)
        for cf in reversed(pa): v = v * b + cf
        tot += (abs(float(v.mid())) + float(v.rad())) / n
    return tot * (1 + 1e-12)
class BL:
    def __init__(s, p, nmax=5):
        s.p = [Fr(c) for c in p]; s.q = []; s.dat = []
        for n in range(nmax + 1):
            q = shift(s.p, n); D = [q]
            while len(D[-1]) > 1: D.append(pder(D[-1]))
            d1 = [pval(d, Fr(1)) for d in D]; d0 = [pval(d, Fr(0)) for d in D]
            mom = [sum(q[i] / (i + j + 1) for i in range(len(q))) for j in range(80)]
            s.dat.append(dict(q=q, d1=d1, d0=d0, d1a=[A(v) for v in d1], d0a=[A(v) for v in d0], mom=[A(v) for v in mom],
                              ai=absint(q), ad1=[abs(float(v)) for v in d1], ad0=[abs(float(v)) for v in d0]))
    def _cs(s, n, x, kind):
        """(1/pi) int_0^1 q_n(s) cos(sx) ds (kind 'c') or sin (kind 's'), x arb"""
        D = s.dat[n]; xm = abs(float(x.mid()))
        if xm < 2.5:
            x2 = x * x; tot = arb(0)
            if kind == 'c':
                t = arb(1)
                for j in range(36):
                    tot += t * D['mom'][2 * j]; t = -t * x2 / ((2 * j + 1) * (2 * j + 2))
            else:
                t = x
                for j in range(36):
                    tot += t * D['mom'][2 * j + 1]; t = -t * x2 / ((2 * j + 2) * (2 * j + 3))
            return (tot + arb(0, 1e-40 * D['ai'])) / PI
        ix = 1 / x; pw = ix; reT = arb(0); imT = arb(0); reS = arb(0); imS = arb(0)
        for k in range(len(D['d1'])):
            sg = -1 if k % 2 else 1; re, im = MI[(k + 1) % 4]
            if D['d1'][k] != 0:
                if re: reT += sg * re * D['d1a'][k] * pw
                if im: imT += sg * im * D['d1a'][k] * pw
            if D['d0'][k] != 0:
                if re: reS += sg * re * D['d0a'][k] * pw
                if im: imS += sg * im * D['d0a'][k] * pw
            pw = pw * ix
        co, si = x.cos(), x.sin()
        # int q e^{isx} = e^{ix} T - S ;  Re = cos reT - sin imT - reS ; Im = sin reT + cos imT - imS
        if kind == 'c': return (co * reT - si * imT - reS) / PI
        return (si * reT + co * imT - imS) / PI
    def der(s, n, x):
        """G_p^(n)(x)"""
        r = n % 4
        if r == 0: return s._cs(n, x, 'c')
        if r == 1: return -s._cs(n, x, 's')
        if r == 2: return -s._cs(n, x, 'c')
        return s._cs(n, x, 's')
    def renv(s, n, R):
        """upper bound of sup_{|x| >= R} |G_p^(n)(x)| (vectorised in R)"""
        D = s.dat[n]; R = np.asarray(R, float); Rs = np.maximum(R, 1e-300)
        par = 1 if n % 2 == 0 else 0           # cos-type: s=0 terms with k odd survive ; sin-type: k even
        with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
            e = sum(D['ad1'][k] / Rs**(k + 1) for k in range(len(D['ad1'])) if D['ad1'][k] > 0)
            e = e + sum(D['ad0'][k] / Rs**(k + 1) for k in range(len(D['ad0'])) if D['ad0'][k] > 0 and k % 2 == par)
            e = np.where(R > 1.0, e / math.pi, np.inf)
        return np.minimum(D['ai'] / math.pi, e) * (1 + 1e-12)
QA = ['1', '3', '3.12', '2.44', '16.598', '-31.837', '27.276', '19.53']
def _mul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
FQ = _mul(_mul(_mul([Fr(1), Fr(-1)], [Fr(1), Fr(-1)]), [Fr(1), Fr(-1)]), [Fr(v) for v in QA])
M1 = None; FJ = None
def get(kind):
    global M1, FJ
    if kind == 1:
        if M1 is None: M1 = BL(FQ)
        return M1
    if FJ is None: FJ = BL([Fr(1), Fr(-1)])
    return FJ
