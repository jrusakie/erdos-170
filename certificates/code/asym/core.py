# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""core.py -- exact data and rigorous (arb ball) evaluation for the asymptotic (F1) proof of the piece asym.

Objects (unit coordinates, see [asym-01]):
  f(s) = (1-s)^3 q(s) on [0,1], q = [1, 3, 3.12, 2.44, 16.598, -31.837, 27.276, 19.53] (exact decimals);
  m := M1inf = G_f,  G_p(x) := (1/pi) int_0^1 p(s) cos(s x) ds;  K1inf = m*m = G_{f^2};
  exact far-field form (integration by parts, finite since deg f = 10), for x > 0:
     pi m(x) = A(x) + Re(e^{ix} B(x)),   A(x) = sum_{k odd} (-1)^((k+1)/2) f^(k)(0) x^-(k+1),   B(x) = sum_k (-1)^k f^(k)(1) (ix)^-(k+1).
All numbers returned as 'upper' or 'lower' are rigorous (arb balls, endpoints taken outward)."""
import math
from fractions import Fraction as Fr
from flint import arb, acb, ctx
ctx.prec = 128
PI = arb.pi()

QA = ['1', '3', '3.12', '2.44', '16.598', '-31.837', '27.276', '19.53']
def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
def pder(p): return [i * p[i] for i in range(1, len(p))] or [Fr(0)]
def pval(p, s): return sum(c * s**i for i, c in enumerate(p))
def shift(p, n): return [Fr(0)] * n + list(p)
QF = [Fr(v) for v in QA]
F = pmul(pmul(pmul([Fr(1), Fr(-1)], [Fr(1), Fr(-1)]), [Fr(1), Fr(-1)]), QF)       # f, degree 10
F2 = pmul(F, F)                                                                    # f^2, degree 20
def A_(fr): return arb(fr.numerator) / arb(fr.denominator)
def up(a):  # rigorous upper endpoint of an arb ball, as float rounded up
    v = a.mid() + a.rad(); x = float(v)
    return math.nextafter(x, math.inf) if x < float('inf') else x
def lo(a):
    v = a.mid() - a.rad(); x = float(v)
    return math.nextafter(x, -math.inf)

def derivs_at(p, s0):
    D = [list(p)]
    while len(D[-1]) > 1: D.append(pder(D[-1]))
    return [pval(d, s0) for d in D]
F0 = derivs_at(F, Fr(0)); F1 = derivs_at(F, Fr(1))            # f^(k)(0), f^(k)(1), k = 0..10
assert F1[0] == F1[1] == F1[2] == 0 and F0[0] == 1 and F0[1] == 0
# coefficients of A (real) and B (complex = real or imaginary per k)
ACO = {k: (-1)**((k + 1) // 2) * F0[k] for k in range(1, len(F0), 2) if F0[k] != 0}   # A(x) = sum ACO[k] x^-(k+1)
def bco(k):
    """b_k with B(x) = sum b_k x^-(k+1):  b_k = (-1)^k f^(k)(1) (-i)^(k+1); returns (re, im) as Fractions"""
    v = (-1)**k * F1[k]; r = (k + 1) % 4          # (-i)^r : 0 -> 1, 1 -> -i, 2 -> -1, 3 -> i
    return {0: (v, Fr(0)), 1: (Fr(0), -v), 2: (-v, Fr(0)), 3: (Fr(0), v)}[r]
BCO = {k: bco(k) for k in range(len(F1)) if F1[k] != 0}

def rising(k, i):
    r = 1
    for j in range(1, i + 1): r *= (k + j)
    return r

# ------------------------------------------------------------------ far-field bounds (exact rationals -> arb)
def A_lower_scaled(y0):
    """lower bound of A(y) y^4 for all y >= y0 (> 0):  f'''(0) - sum_{k>=5} |ACO_k| y0^(3-k)"""
    y0 = Fr(y0); v = ACO[3] - sum(abs(ACO[k]) * y0**(3 - k) for k in ACO if k >= 5)
    return v
def alpha(i, y0):
    """upper bound of sup_{y >= y0} |A^(i)(y)| y^(4+i)"""
    y0 = Fr(y0); return sum(abs(ACO[k]) * rising(k, i) * y0**(3 - k) for k in ACO)
def beta(i, y0):
    """upper bound of sup_{y >= y0} |B^(i)(y)| y^(4+i):  sqrt(R^2 + I^2), R (I) = sums over k with real (imaginary) b_k"""
    y0 = Fr(y0); R = Fr(0); I = Fr(0)
    for k, (re, im) in BCO.items():
        t = (abs(re) + abs(im)) * rising(k, i) * y0**(3 - k)
        if re != 0: R += t
        else: I += t
    return (A_(R)**2 + A_(I)**2).sqrt()
def EX(X):
    """upper bound (arb) of E_X = sup_{|x| >= X} x^4 |m(x)|  (X > 0): (1/pi)[sum |ACO_k| X^(3-k) + beta(0, X)]"""
    X = Fr(X); return (A_(sum(abs(ACO[k]) * X**(3 - k) for k in ACO)) + beta(0, X)) / PI

# ------------------------------------------------------------------ band-limited functions in arb
class GP:
    """G_p and derivatives: G_p^(n)(x) = (1/pi) Re( i^n J_n(x) ),  J_n(x) = int_0^1 s^n p(s) e^{isx} ds."""
    def __init__(s, p, nmax=4, nmom=90):
        s.p = [Fr(c) for c in p]; s.dat = []
        for n in range(nmax + 1):
            q = shift(s.p, n)
            d1 = derivs_at(q, Fr(1)); d0 = derivs_at(q, Fr(0))
            mom = [sum(q[i] / (i + j + 1) for i in range(len(q))) for j in range(nmom)]
            s.dat.append(dict(q=q, d1=[A_(v) for v in d1], d0=[A_(v) for v in d0], d1f=d1, d0f=d0,
                              mom=[A_(v) for v in mom], ai=s._absint(q),
                              ibp=[abs(a) + abs(b) for a, b in zip(d1, d0)]))
    @staticmethod
    def _absint(q, n=2000):
        """rigorous upper bound of int_0^1 |q|"""
        tot = arb(0)
        for i in range(n):
            b = arb(2 * i + 1) / (2 * n) + arb(0, math.nextafter(1.0 / (2 * n), math.inf))   # ball containing [i/n, (i+1)/n]
            v = arb(0)
            for cf in reversed(q): v = v * b + A_(cf)
            tot += abs(v)
        return arb(up(tot / n))
    def J(s, n, x, xs=6.0):
        """J_n(x) as acb, x arb real"""
        D = s.dat[n]; xm = abs(float(x.mid())) + float(x.rad())
        if xm <= xs:
            Jt = 70; ix = acb(0, 1) * x; t = acb(1); tot = acb(0)
            for j in range(Jt):
                tot += t * D['mom'][j]; t = t * ix / (j + 1)
            err = arb(xs)**Jt / arb(math.factorial(Jt)) * D['ai']
            return tot + acb(arb(0, up(err)), arb(0, up(err)))
        ix = acb(0, 1) * x; e = ix.exp(); w = 1 / ix; pw = w; tot = acb(0)
        for k in range(len(D['d1'])):
            sg = -1 if k % 2 else 1
            tot += sg * (D['d1'][k] * e - D['d0'][k]) * pw
            pw = pw * w
        return tot
    def der(s, n, x):
        v = s.J(n, x) * (acb(0, 1)**n)
        return v.real / PI
    def env(s, n, a):
        """upper bound (float) of sup_{|x| >= a} |G_p^(n)(x)|:  min( (1/pi) int|s^n p| , (1/pi) sum_k (|q^(k)(1)|+|q^(k)(0)|)/a^(k+1) )"""
        D = s.dat[n]; g = up(D['ai'] / PI)
        if a > 1.0:
            aa = Fr(a)                                   # exact value of the float a
            e = sum(Fr(c) / aa**(k + 1) for k, c in enumerate(D['ibp']))
            g = min(g, up(A_(e) / PI))
        return g
    def cell_sup(s, n, a, b):
        """rigorous upper bound of sup_{x in [a,b]} |G_p^(n)(x)| (0 <= a < b): Taylor at the midpoint to order 2 + envelope of the 3rd derivative"""
        xm = (arb(a) + arb(b)) / 2; r = (arb(b) - arb(a)) / 2
        v = [abs(s.der(n + j, xm)) for j in range(3)]
        e3 = s.env(n + 3, float(a))
        return up(v[0] + r * v[1] + r * r / 2 * v[2] + r**3 / 6 * arb(e3))
    def cell_min(s, n, a, b):
        """rigorous lower bound of min_{x in [a,b]} G_p^(n)(x): exact min of the quadratic Taylor polynomial at the midpoint minus the cubic remainder"""
        xm = (arb(a) + arb(b)) / 2; r = (arb(b) - arb(a)) / 2
        g0, g1, g2 = [s.der(n + j, xm) for j in range(3)]
        e3 = s.env(n + 3, float(a))
        # min over |d| <= r of g0 + g1 d + g2 d^2/2, done on the endpoints and (if g2 > 0) the vertex, all in arb
        cands = [g0 - g1 * r + g2 * r * r / 2, g0 + g1 * r + g2 * r * r / 2]
        if lo(g2) > 0:
            dv = -g1 / g2
            if abs(float(dv.mid())) < float(r.mid()): cands.append(g0 - g1 * g1 / (2 * g2))
        elif up(g2) > 0:  # sign of g2 undetermined: use the crude bound
            cands.append(g0 - abs(g1) * r - abs(g2) * r * r / 2)
        m = min(lo(c) for c in cands)
        return m - up(r**3 / 6 * arb(e3))

MG = None; KG = None
def m_G():
    global MG
    if MG is None: MG = GP(F, nmax=6)
    return MG
def k_G():
    global KG
    if KG is None: KG = GP(F2, nmax=5, nmom=110)
    return KG

# ------------------------------------------------------------------ window w(t) = (1-t^2)^3 on |t| <= 1 (0 outside) and derivatives
WP = [[Fr(1), Fr(0), Fr(-3), Fr(0), Fr(3), Fr(0), Fr(-1)]]
for _ in range(4): WP.append(pder(WP[-1]))
def wpoly(j, t):
    """j-th derivative polynomial of (1-t^2)^3 at arb t (no truncation)"""
    v = arb(0)
    for cf in reversed(WP[j]): v = v * t + A_(cf)
    return v
def w_sup(j, ta, tb):
    """rigorous upper bound of sup_{tau in [ta,tb]} |w^(j)(tau)|, tau >= 0 assumed (w even), w = 0 for tau >= 1"""
    ta = max(0.0, ta)
    if ta >= 1.0: return 0.0
    tb2 = min(tb, 1.0)
    ball = (arb(ta) + arb(tb2)) / 2 + arb(0, (tb2 - ta) / 2 * (1 + 1e-15) + 1e-300)
    return up(abs(wpoly(j, ball)))
def w_lower(ta, tb):
    """rigorous lower bound of min_{tau in [ta,tb]} w(tau) (w decreasing on [0,1], 0 beyond), ta >= 0"""
    if tb >= 1.0: return 0.0
    return max(0.0, lo(wpoly(0, arb(tb))))
