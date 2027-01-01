# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/ysolve.py -- builds the approximant Y~ of the response function of main-05 7.1 (this step proves nothing; ycert.py certifies).
   a Y + S_h^T Y = W + W*p  on [b,1]   (S_h^T Y(x) = int Y(t)[h(x-t)+h(x+t)]dt),   then the explicit continuation to [1,1.2] (ycert.py).
Method: Chebyshev collocation (degree n-1 on each of the 13 pieces of refaudit's partition), matrix in double precision with EXACT Gauss rules
(the integrands are polynomials after splitting at the break points of h~), right-hand side and residual in arb (exact piecewise polynomials),
iterative refinement.  Output: data/ref2/Ytilde.json (Chebyshev coefficients per piece, exact rationals p/q)."""
import sys, json, time
sys.path.insert(0, 'code/ref2')
from base import *
import numpy as np
from numpy.polynomial import chebyshev as C

def float_poly(q): return np.array([float(c.mid()) for c in q.coeffs()] or [0.])
class Hd:
    """double evaluation of a PW (refaudit) function, 0 outside its support"""
    def __init__(s, F):
        s.P = np.array([float(arb(q).mid()) for q in F.P]); s.c = np.array([float(arb(c).mid()) for c in F.c]); s.r = np.array([float(arb(r).mid()) for r in F.r])
        s.co = [float_poly(q)[::-1] for q in F.f]
    def __call__(s, x):
        x = np.asarray(x, float); out = np.zeros_like(x); i = np.searchsorted(s.P, x, side='right') - 1; ok = (x >= s.P[0]) & (x < s.P[-1]) | (x == s.P[-1])
        i = np.clip(i, 0, len(s.co) - 1)
        for k in np.unique(i[ok]):
            m = ok & (i == k); out[m] = np.polyval(s.co[k], (x[m] - s.c[k]) / s.r[k])
        return out

def cheb_to_pw(P, coefs):
    """PW with arb_poly pieces from Chebyshev coefficient lists (exact rationals)"""
    n = max(len(c) for c in coefs); T = [arb_poly([1]), arb_poly([0, 1])]
    while len(T) < n: T.append(arb_poly([0, 2]) * T[-1] - T[-2])
    polys = []
    for co in coefs:
        q = arb_poly([0])
        for k, c in enumerate(co): q += T[k] * arb(c)
        polys.append(q)
    return PW(P, polys)

def rhs_pw(r, X=fmpq(6, 5)):
    """W~ + W~*p~ on [b~, X] (exact PW).  W~*p~(x) = int W~(u) p~(x+u) du = corr(W_even, p~)"""
    b = r.bq; Wf = r.Wfull; cut = min(q for q in Wf.P if q >= X + fmpq(1, 10)); Wc = restrict_to(Wf, b, cut); We = even(Wc)
    Wp = corr(We, r.p, b, X); Wr = restrict_to(Wc, b, X); return add(Wr, Wp, 1, clip(merge(Wr.P, Wp.P), b, X)), Wr, Wp

def STY_pw(r, Y, lo, hi):
    """S_{h~}^T Y on [lo,hi] (exact): int Y(t)h(x-t)dt + int Y(t)h(x+t)dt = corr(Y^-,h)(x) + corr(Y,h)(x)"""
    A = corr(Y.reflect(), r.h, lo, hi); B = corr(Y, r.h, lo, hi); return add(A, B, 1, clip(merge(A.P, B.P), lo, hi))

def residual_pw(r, Y, RHS):
    b, one = r.bq, r.one; S = STY_pw(r, Y, b, one); R1 = restrict_to(RHS, b, one); P = clip(merge(S.P, Y.P, R1.P), b, one)
    return add(add(Y.scale(r.a), S, 1, P), R1, -1, P)

def build_matrix(r, P, n, hd):
    Pf = np.array([float(arb(q).mid()) for q in P]); Ph = hd.P; m = len(Pf) - 1; N = m * n
    zc = np.cos((2 * np.arange(n) + 1) * np.pi / (2 * n))[::-1]; X = np.concatenate([(Pf[l] + Pf[l + 1]) / 2 + (Pf[l + 1] - Pf[l]) / 2 * zc for l in range(m)])
    gx, gw = np.polynomial.legendre.leggauss(32); a0 = float(r.a.mid()); A = np.zeros((N, N))
    for l in range(m):                                                       # a0 * basis at the nodes of its own piece
        A[l * n:(l + 1) * n, l * n:(l + 1) * n] += a0 * C.chebvander(zc, n - 1)
    for i, x in enumerate(X):
        for l in range(m):
            lo, hi = Pf[l], Pf[l + 1]; cuts = sorted(set([lo, hi] + [t for t in np.concatenate([x - Ph, Ph - x]) if lo < t < hi]))
            row = np.zeros(n)
            for u, v in zip(cuts[:-1], cuts[1:]):
                t = (u + v) / 2 + (v - u) / 2 * gx; wt = (v - u) / 2 * gw; f = hd(x - t) + hd(x + t)
                if not f.any(): continue
                z = (2 * t - lo - hi) / (hi - lo); row += (C.chebvander(z, n - 1) * (wt * f)[:, None]).sum(0)
            A[i, l * n:(l + 1) * n] += row
    return A, X

def eval_pw_at(F, X):
    out = np.zeros(len(X))
    for i, x in enumerate(X): out[i] = float(at(F, arb(float(x))).mid())
    return out

def solve(r, n=28, iters=4, verbose=True):
    t0 = time.time(); b, one = r.bq, r.one; P = list(r.h.P); hd = Hd(r.h)
    RHS, Wr, Wp = rhs_pw(r); A, X = build_matrix(r, P, n, hd); lu = np.linalg.inv(A)
    if verbose: print('matrix %dx%d built, cond~%.1e, time %.1f' % (A.shape[0], A.shape[1], np.linalg.cond(A), time.time() - t0), flush=True)
    f = eval_pw_at(RHS, X); c = lu @ f; c = np.linalg.solve(A, f)
    m = len(P) - 1; coef = [[fmpq(*float(v).as_integer_ratio()) for v in c[l * n:(l + 1) * n]] for l in range(m)]
    hist = []
    for it in range(iters + 1):
        Y = cheb_to_pw(P, coef); res = residual_pw(r, Y, RHS); e = supnorm(res); hist.append(float(e))
        if verbose: print('  iteration %d: sup|residual| on [b,1] <= %.3e   (time %.1f)' % (it, float(e), time.time() - t0), flush=True)
        if it == iters: break
        rv = eval_pw_at(res, X); d = np.linalg.solve(A, -rv)
        coef = [[coef[l][k] + fmpq(*float(d[l * n + k]).as_integer_ratio()) for k in range(n)] for l in range(m)]
    return P, coef, hist, Y, RHS, res

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 28; it = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    r = Ref(); P, coef, hist, Y, RHS, res = solve(r, n, it)
    json.dump(dict(README='Y~ on [b~,1]: piece i on [P_i,P_{i+1}], Y~ = sum_k coef[i][k] T_k(z), z=(2x-P_i-P_{i+1})/(P_{i+1}-P_i); exact rationals "p/q". Written by code/ref2/ysolve.py',
                   n=n, P=['%s/%s' % (q.p, q.q) for q in P], coef=[['%s/%s' % (c.p, c.q) for c in co] for co in coef], residual_history=hist), open(OUT + 'Ytilde.json', 'w'))
    xs = [r.bq + fmpq(1, 10**9), fmpq(1, 5), fmpq(3, 10), fmpq(1, 2), fmpq(7, 10), fmpq(9, 10), fmpq(1)]
    print('Y~ at', [(float(arb(x)), float(at(Y, x, -1 if x == 1 else 1).mid())) for x in xs])
