# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/filters.py -- The Legendre filter shapes of the large-V chain (round2-spec section 4) as exact objects, and their physical kernels.

Unit variables (filtA conventions, code/filtA/exact.py imported read-only): M_x(v) = sum_j m_j P_2j(v) on [-1,1] (float64 data read as exact
dyadic rationals, exact renormalisation int M_x = 1 when m_0 != 1/2, as filtA does), K_x(u) = int M_x(u/2-s) M_x(u/2+s) ds on [0,2] (even),
Ks_j(u) = int s^{2j} M_x(u/2-s) M_x(u/2+s) ds, K_beta = sum_j beta^{2j}/(2j)! Ks_j (= delta K_lam(delta u), beta = lambda delta).
Physical: M(s) = M_x(s/delta)/delta, K(u) = K_x(|u|/delta)/delta, K_lam(u) = K_beta(|u|/delta)/delta, Kt(u) = e^{-lam u/2} K_lam(u)."""
import sys, os, math, hashlib
sys.path.insert(0, 'code/e2run/g')
sys.path.insert(0, 'code/filtA')
from common import *
import exact as FX                        # filtA's exact constructions (read-only import)
import numpy as np
BASE = './'
# name: (file, c, V-range of the chain (round2-spec section 4), sha256 prefix recorded in filtA-01 section 11)
SHAPES = {'A': ('data/main/f9_t0.95_c13.27_e0.0024.npy', fmpq(1327, 100), (fmpq(1122, 10 ** 8), fmpq(163, 10 ** 7)), '87ba054c78f42e0c'),
          'B': ('data/main/f9_t0.95_c16_e0.0016.npy', fmpq(16), (fmpq(651, 10 ** 8), fmpq(1122, 10 ** 8)), 'c03d1780f5faffdd'),
          'C': ('data/main/f9_t0.95_c21_e0.0009.npy', fmpq(21), (fmpq(15, 10 ** 7), fmpq(651, 10 ** 8)), '9ba5d8b3e2477fcd'),
          'G43': ('data/filtA/design/s435_e2.5e-4.npy', fmpq(87, 2), (fmpq(449, 10 ** 9), fmpq(15, 10 ** 7)), '36a6acfcdca5e22a'),
          'G80c': ('data/filtA/design/s80_e4e-5_k5e-5.npy', fmpq(80), (THETA * (fmpq(55, 1000) / 358) ** 2, fmpq(449, 10 ** 9)), 'cc0a999807e1bd62')}
JMAX = 9                                  # K_lam series: terms beta^{2j}/(2j)!, j <= 9 ; remainder <= beta^20/20! cosh(beta) B(0)

def toarb(q):
    n = q.degree(); return arb_poly([arb(q[i]) for i in range(n + 1)]) if n >= 0 else arb_poly([0])

class Shape:
    def __init__(s, name, verbose=True):
        fn, c, (Vlo, Vhi), sha = SHAPES[name]; s.name, s.c, s.Vlo, s.Vhi = name, c, Vlo, Vhi
        h = hashlib.sha256(open(BASE + fn, 'rb').read()).hexdigest()[:16]; assert h == sha, 'filter file hash mismatch'
        s.mq = FX.load_m(BASE + fn); S = FX.Shape(s.mq, J=JMAX, nmax=1); s.S = S
        s.M = S.M; s.K = S.K; s.Ks = S.Ks; s.B = S.B; s.d = S.d
        # delta range: delta = c sqrt(V/theta)
        s.dlo = float(c) * math.sqrt(float(Vlo / THETA)); s.dhi = float(c) * math.sqrt(float(Vhi / THETA))
        if verbose: print('shape %s: c=%s deg M=%d, deg K=%d, delta in [%.6f, %.6f], int M_x=%s, K_x(0)=%.6f' % (name, c, s.d, s.K.degree(), s.dlo, s.dhi, s.M.integral()(1) - s.M.integral()(-1), float(s.K(0))), flush=True)
    def V_of(s, dl): return THETA * (dl / s.c) ** 2               # exact rational for rational dl
    def Kbeta(s, beta):
        """exact truncated series sum_{j<=JMAX} beta^{2j}/(2j)! Ks_j (beta rational)"""
        acc = fmpq_poly([0])
        for j, q in enumerate(s.Ks): acc += q * (beta ** (2 * j) / math.factorial(2 * j))
        return acc
    def phys(s, dl):
        """physical kernels for the rational half-width dl, as PW (ball coefficients enclosing exact polynomials):
        M on [-dl,dl], K and K_lam on [-2dl,0,2dl], Kt(u) = e^{-lam u/2} K_lam(u) and Ktr(u) = Kt(-u) (Taylor of the exponential, remainder epsKt)"""
        out = {}; idl = arb(1 / dl)
        out['M'] = PW([-dl, dl], [toarb(s.M(fmpq_poly([0, dl])) * (1 / dl))]) if False else PW([-dl, dl], [toarb(s.M) * idl])
        Kp = s.K(fmpq_poly([1, 1])); Km = s.K(fmpq_poly([1, -1]))                 # K_x(1+z) on [0,2dl], K_x(1-z) on [-2dl,0]
        out['K'] = PW([-2 * dl, 0 * dl, 2 * dl], [toarb(Km) * idl, toarb(Kp) * idl])
        beta = LAM * dl; Kb = s.Kbeta(beta); Kbp = Kb(fmpq_poly([1, 1])); Kbm = Kb(fmpq_poly([1, -1]))
        out['Klam'] = PW([-2 * dl, 0 * dl, 2 * dl], [toarb(Kbm) * idl, toarb(Kbp) * idl])
        # e^{-lam u/2}: on [0,2dl], u = dl(1+z): e^{-beta/2} e^{-beta z/2};  on [-2dl,0], u = dl(-1+z): e^{beta/2} e^{-beta z/2}
        T, rem = exp_poly(-arb(beta) / 2, 34); e2 = (arb(beta) / 2).exp()
        out['Kt'] = PW([-2 * dl, 0 * dl, 2 * dl], [toarb(Kbm) * idl * e2 * T, toarb(Kbp) * (idl / e2) * T])
        out['Ktr'] = out['Kt'].reflect()
        # bound of the neglected parts (relative to |K_lam|-type sizes): Taylor remainder of the exponential and the cosh-series tail
        Bmax = arb(s.B(0)) if True else None
        tail = arb(beta) ** (2 * JMAX + 2) / arb.fac_ui(2 * JMAX + 2) * arb(beta).cosh() * Bmax / arb(dl)     # sup |K_lam - series| (physical)
        out['eps_series'] = U_(tail); out['eps_exp'] = U_(rem * (arb(beta) / 2).exp())
        out['dl'] = dl; out['V'] = s.V_of(dl); out['beta'] = beta
        return out

if __name__ == '__main__':
    import time
    for nm in (sys.argv[1:] or list(SHAPES)):
        t0 = time.time(); S = Shape(nm); t1 = time.time()
        k = S.phys(fmpq(5, 100)); print('  build %.1f s, phys %.2f s; int K = %s, int K_lam = %s, eps %.1e %.1e' % (t1 - t0, time.time() - t1, k['K'].integral().str(15), k['Klam'].integral().str(15), float(k['eps_series']), float(k['eps_exp'])), flush=True)
