# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""sharp.py -- rigorous evaluation (arb / acb) of the signed moments and of the leak majorant of one filtB-type shape
(c fixed, unit coordinates):  M1 = m(x) w(2x/c) / Z1,  w(t) = (1-t^2)^3_+,  M2 = Fej(x) (1-x^2/c^2)^2_+ / Z2.

* m_acb(x): holomorphic enclosure of m = M1inf for a complex ball x (m is entire):
    |x| <= 12: even Taylor series m(x) = (1/pi) sum_j (-1)^j x^(2j)/(2j)! int_0^1 s^(2j) f, NT terms, remainder
               <= R^(2NT)/(2NT)! cosh(R) int_0^1 f  (|int s^(2j) f| <= int f since f >= 0);
    |x| > 12 : exact finite integration by parts  m = (J(x) + J(-x))/(2 pi),  J(x) = sum_k (-1)^k (f^(k)(1) e^{ix} - f^(k)(0)) (ix)^-(k+1).
* fej_acb(x) = (1/(2 pi)) sinc(x/2)^2 (entire).
* moment1(c, k) = int x^(2k) m(x) w(2x/c) dx and moment2(c, k) = int x^(2k) Fej(x) (1-x^2/c^2)^2 dx by acb.integral
  (rigorous for entire integrands; the 'analytic' flag can be ignored).
* leak majorant (filtB-01 section 6, re-derived in [asym-01] section 6): for z >= 1, y = lam/2,
    |M1^(z+iy)| <= e^{c1 y}/(2 pi Z1) I1(z),  I1(z) = int_{-1}^{1} f(|s|) min(c1 32/35, 278/(c1^3 (z-s)^4)) ds,  c1 = c/2,
    |M2^(z+iy)| <= e^{c y}/(2 pi Z2) I2(z),   I2(z) = int_{-1}^{1} (1-|s|) min(c 16/15, 40/(c^2 (z-s)^3)) ds,
  I1, I2 evaluated in closed form (Taylor expansion of the polynomial f about s = z and s = -z; logs and powers), so the only
  discretisation is in z: on [z_a, z_b] the sup of d(z)|M^|^2 is <= d(z_b) U(z_a)^2 (U decreases, d increases on [1, z*],
  z* = pi/(2 sqrt th); beyond z*, d = cos^2 sqrt th and the sup is <= cos^2(sqrt th) U(z*)^2)."""
import sys, math
from fractions import Fraction as Fr
sys.path.insert(0, 'code/asym')
import core
from core import arb, acb, A_, PI, up, lo

F = core.F
FA = [A_(v) for v in F]
FD0 = [A_(v) for v in core.F0]; FD1 = [A_(v) for v in core.F1]
NT = 50
MOM2 = [A_(sum(F[i] / (i + 2 * j + 1) for i in range(len(F)))) for j in range(NT)]
INTF = A_(sum(F[i] / (i + 1) for i in range(len(F))))          # int_0^1 f (f >= 0: consts.py checks q > 0)
FACT2NT = arb(math.factorial(2 * NT))

def m_acb(x):
    r = abs(x); rm = float(r.mid()) + float(r.rad())
    if rm <= 12.0:
        x2 = x * x; t = acb(1); tot = acb(0)
        for j in range(NT):
            tot += t * MOM2[j]; t = -t * x2 / ((2 * j + 1) * (2 * j + 2))
        R = arb(math.nextafter(rm, math.inf))
        e = up(R**(2 * NT) / FACT2NT * R.cosh() * INTF)
        return (tot + acb(arb(0, e), arb(0, e))) / PI
    ix = acb(0, 1) * x
    e1 = ix.exp(); e2 = (-ix).exp(); w = 1 / ix
    tot = acb(0); pw = w; pwm = -w
    for k in range(len(FD1)):
        sg = -1 if k % 2 else 1
        tot += sg * ((FD1[k] * e1 - FD0[k]) * pw + (FD1[k] * e2 - FD0[k]) * pwm)
        pw = pw * w; pwm = -pwm * w
    return tot / (2 * PI)

def fej_acb(x):
    return (x / 2).sinc()**2 / (2 * PI)

def moment1(c, k, tol=1e-28):
    """int_R x^(2k) m(x) w(2x/c) dx  (arb enclosure)"""
    c1 = arb(c) / 2
    def g(x, an):
        t = x / c1
        return x**(2 * k) * m_acb(x) * (1 - t * t)**3
    return 2 * acb.integral(g, 0, c1, rel_tol=tol, abs_tol=tol).real

def moment2(c, k, tol=1e-28):
    """int_R x^(2k) Fej(x) (1-x^2/c^2)^2 dx  (arb enclosure)"""
    cc = arb(c)
    def g(x, an):
        t = x / cc
        return x**(2 * k) * fej_acb(x) * (1 - t * t)**2
    return 2 * acb.integral(g, 0, cc, rel_tol=tol, abs_tol=tol).real

# ------------------------------------------------------------------ leak majorant
BIN = [[math.comb(i, j) for j in range(11)] for i in range(11)]
def taylor(z):
    """d_j = f^(j)(z)/j!, j = 0..10, for arb z"""
    zp = [arb(1)]
    for _ in range(10): zp.append(zp[-1] * z)
    return [sum((FA[i] * BIN[i][j] * zp[i - j] for i in range(j, 11)), arb(0)) for j in range(11)]
def int_f(a):
    """int_a^1 f(s) ds, a in [0,1]"""
    return sum((FA[i] * (1 - a**(i + 1)) / (i + 1) for i in range(11)), arb(0))
def int_f_pow4(z, b):
    """int_0^b f(s) (z-s)^-4 ds for 0 < b < z"""
    d = taylor(z); Aa = z; Bb = z - b; tot = arb(0)
    for j in range(11):
        p = j - 4
        phi = (Aa / Bb).log() if p == -1 else (Aa**(p + 1) - Bb**(p + 1)) / (p + 1)
        tot += (-1)**j * d[j] * phi
    return tot
def int_f_neg_pow4(z):
    """int_0^1 f(u) (z+u)^-4 du, z > 0"""
    e = taylor(-z); tot = arb(0)
    for j in range(11):
        p = j - 4
        phi = ((1 + z) / z).log() if p == -1 else ((1 + z)**(p + 1) - z**(p + 1)) / (p + 1)
        tot += e[j] * phi
    return tot
T0 = (278.0 * 35 / 32)**0.25          # crossover of the two bounds of |w3^|; any split point gives a valid bound
T1 = (40.0 * 15 / 16)**(1.0 / 3)      # same for |w2^|
def I1(z, c):
    c1 = arb(c) / 2; tau = arb(T0) / c1; b = z - tau
    if lo(b - 1) >= 0:      # no flat part
        flat = arb(0); dec = int_f_pow4(z, arb(1))
    else:
        assert up(b - 1) < 0 and lo(b) > 0
        flat = int_f(b); dec = int_f_pow4(z, b)
    return c1 * arb(32) / 35 * flat + arb(278) / c1**3 * (dec + int_f_neg_pow4(z))
def I2(z, c):
    cc = arb(c); tau = arb(T1) / cc; b = z - tau
    H = lambda s: (1 - z) / (2 * (z - s)**2) + 1 / (z - s)
    if lo(b - 1) >= 0:
        flat = arb(0); dec = H(arb(1)) - H(arb(0))
    else:
        assert up(b - 1) < 0 and lo(b) > 0
        flat = (1 - b)**2 / 2; dec = H(b) - H(arb(0))
    neg = 1 / (2 * (1 + z)) + (1 + z) / (2 * z**2) - 1 / z
    return cc * arb(16) / 15 * flat + arb(40) / cc**2 * (dec + neg)

TH = arb('0.95'); ST = TH.sqrt(); KE = ST.cos()**2
ZSTAR = PI / (2 * ST)
def dfun(z):
    """d(z) = cos^2 sqrt(th) - cos_+^2(sqrt(th) z) for 1 <= z <= z* (increasing there)"""
    return KE - (ST * z).cos()**2
def leak_sups(c, lam, Z1lo, Z2lo, nz=1500):
    """rigorous upper bounds (floats) of L1 = sup_{z>=1} d(z)|M1^(z+i lam/2)|^2 and L2 (same for M2); also the z of the max cell"""
    y = arb(lam) / 2; out = []
    for comp in (1, 2):
        cw = c / 2 if comp == 1 else c
        pref = ((arb(cw) * y).exp() / (2 * PI * arb(Z1lo if comp == 1 else Z2lo)))
        Ifun = I1 if comp == 1 else I2
        zs = float(ZSTAR.mid()) - 1e-9 - 1.0
        gmin = 1e-3 / cw
        grid = [arb(1)] + [1 + arb(gmin * (zs / gmin)**(k / (nz - 1))) for k in range(nz)]
        U = [pref * Ifun(z, c) for z in grid]
        best = 0.0; zb = None
        for k in range(len(grid) - 1):
            v = up(dfun(grid[k + 1]) * U[k]**2)
            if v > best: best, zb = v, float(grid[k].mid())
        vt = up(KE * U[-1]**2)          # z >= grid[-1] (< z*): d <= cos^2 sqrt th, U <= U(grid[-1])
        if vt > best: best, zb = vt, float(grid[-1].mid())
        out.append((best, zb))
    return out
