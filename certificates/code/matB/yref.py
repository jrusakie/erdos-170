# Erdos Problem 170, certificate package.  Piece matB: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matB/yref.py -- double-precision CANDIDATE for the response function Y (nothing is proved here; the proof is yrig.py).

Y solves on [b,1]:   a0 Y(x) + int_b^1 Y(t) [h(x-t) + h(x+t)] dt = W(x) + (W*p)(x),   (W*p)(x) = int_b^1 W(x-t) p(t) dt,
with h = h_{a*} on [b,1] (0 outside, h(1)=1/a0), W even, W = w on [b,1], 0 on (-b,b).  For x in [b,1] the integral only sees Y on [b,1-b],
so this is a closed equation on [b,1] (main-05 7.1 writes [b,1.2]; the part (1,1.2] is an explicit extension and is not needed by (C),
because |x-y| <= 1-b+2*delta' < 1 on I'x I').
Method: collocation, Chebyshev polynomial of degree ND on each of the 13 pieces of the certified approximants (breaks {k b},{1-k b},8b-1,2-8b),
integrals by Gauss rules split at every break of the integrand.  Output: Chebyshev coefficients per piece (data/matB/ycand.json)."""
import sys, json, os
import numpy as np
from numpy.polynomial import chebyshev as C
from numpy.polynomial.legendre import leggauss
from fractions import Fraction as Fr
sys.path.insert(0, 'code/refaudit'); import facts as R
D = 'data/'
a0, b, m = R.a, R.b, R.m
AP = json.load(open(D + 'refaudit/approx.json'))
PB = np.array([float(Fr(int(p), int(q))) for p, q in AP['breaks']])          # 14 breaks, 13 pieces of [b,1]
HB = sorted(set(R.pieces('h')) | set(R.pieces('p')) | set(R.pieces('w')) | {b, 1.})
gx, gw = leggauss(16)

def hh(z): return R.h(z)                                                       # 0 outside [b,1], h(1-)=1/a0 at z=1
def WW(z): return R.W(z)
def pp(z): return R.p(z)

def rule(lo, hi, cuts):
    pts = sorted({lo, hi} | {c for c in cuts if lo < c < hi}); X = []; Wt = []
    for u, v in zip(pts[:-1], pts[1:]): X.append((u + v) / 2 + (v - u) / 2 * gx); Wt.append((v - u) / 2 * gw)
    return np.concatenate(X), np.concatenate(Wt)

def rhs(x):
    cuts = [x + s * c for c in HB for s in (1, -1)] + list(HB)
    t, wt = rule(b, 1., cuts); return WW(x) + np.dot(wt, WW(x - t) * pp(t))

def STY(x, Yfun):
    cuts = [x - c for c in HB] + [c - x for c in HB] + list(PB)
    t, wt = rule(b, 1., cuts); return np.dot(wt, Yfun(t) * (hh(x - t) + hh(x + t)))

def solve(ND=20):
    npc = ND + 1; k = np.arange(npc); zc = np.cos(np.pi * (k + .5) / npc)             # Chebyshev points of the first kind
    X = np.concatenate([(u + v) / 2 + (v - u) / 2 * zc for u, v in zip(PB[:-1], PB[1:])]); n = len(X)
    V = C.chebvander(zc, ND); Vi = np.linalg.inv(V)                                  # values -> coefficients on one piece
    A = a0 * np.eye(n); f = np.array([rhs(x) for x in X])
    for i, x in enumerate(X):
        cuts = [x - c for c in HB] + [c - x for c in HB]
        for J, (u, v) in enumerate(zip(PB[:-1], PB[1:])):
            t, wt = rule(u, v, cuts); z = (2 * t - u - v) / (v - u)
            L = C.chebvander(z, ND) @ Vi                                              # Lagrange basis of piece J at t
            A[i, J * npc:(J + 1) * npc] += (wt * (hh(x - t) + hh(x + t))) @ L
    Yv = np.linalg.solve(A, f); coef = [Vi @ Yv[J * npc:(J + 1) * npc] for J in range(len(PB) - 1)]
    return coef

class PWC:
    def __init__(s, P, coef): s.P = np.asarray(P, float); s.c = [np.asarray(q, float) for q in coef]
    def __call__(s, x, der=0):
        x = np.atleast_1d(np.asarray(x, float)); out = np.zeros_like(x); i = np.clip(np.searchsorted(s.P, x, side='right') - 1, 0, len(s.c) - 1)
        ins = (x >= s.P[0]) & (x <= s.P[-1])
        for J in np.unique(i[ins]):
            q = ins & (i == J); u, v = s.P[J], s.P[J + 1]; cc = s.c[J]
            for _ in range(der): cc = C.chebder(cc) * 2 / (v - u)
            out[q] = C.chebval((2 * x[q] - u - v) / (v - u), cc)
        return out

def load():
    J = json.load(open(D + 'matB/ycand.json')); return PWC(J['breaks'], J['cheb'])

if __name__ == '__main__':
    ND = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    coef = solve(ND); Y = PWC(PB, coef)
    xs = np.sort(np.random.default_rng(1).uniform(b, 1, 400)); res = np.array([a0 * Y(x)[0] + STY(x, Y) - rhs(x) for x in xs])
    print('ND %d: residual at 400 random points: max %.2e' % (ND, np.abs(res).max()))
    for x in (b + 1e-12, .2, .3, .5, .7, .8, 1 - b - 1e-12, 1 - b + 1e-12, .9, .95, 1.): print('  Y(%.4f) = %.6f' % (x, Y(x)[0]))
    tail = [abs(c[-1]) + abs(c[-2]) for c in coef]; print('  last two Chebyshev coefficients per piece: max %.1e' % max(tail))
    os.makedirs(D + 'matB', exist_ok=True)
    json.dump(dict(note='candidate Y (double), Chebyshev coefficients per piece of the approximant partition; NOT certified (see yrig.py)',
                   breaks=[repr(float(x)) for x in PB], cheb=[[repr(float(t)) for t in c] for c in coef], ND=ND), open(D + 'matB/ycand.json', 'w'))
