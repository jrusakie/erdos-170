# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_Y.py -- the response function Y of main-05 7.1:   a0 Y + S_h^T Y = W + W*p  on [b,1]   (S_h^T Y(x)=int Y(t)[h(x-t)+h(x+t)]dt).
(For x in [b,1] only Y on [b,1-b] enters S_h^T Y, so the equation on [b,1] is closed; the kernel of inequality (C) needs Y on [b,0.95] only.)

Step 1 (no proof): collocation in double precision (facts.py) with piecewise Chebyshev interpolation on the 13 pieces of refaudit's partition.
Step 2 (COMPUTER-CHECKED, arb): Y~ := the piecewise polynomials (exact rationals), residual r = a~Y~ + S_{h~}^T Y~ - W~ - W~*p~ computed EXACTLY as a
piecewise polynomial with refaudit's corr (correlations of piecewise polynomials), sup|r| by the l1 norm of Chebyshev coefficients.
Then |Y - Y~| <= K'(|r| + |A^T-A~^T||Y~| + |rhs-rhs~|) with K' = |(A^T)^{-1}| <= 4.4493 (refaudit certify.log, window 1e-6, contains b*).
Output: data/matA/Y.json (pieces, coefficients as decimal strings of exact dyadic rationals, error bound).  usage: mA_Y.py [q]"""
import sys, json, time
sys.path.insert(0, 'code/refaudit')
import numpy as np
from numpy.polynomial import chebyshev as Ch
from numpy.polynomial.legendre import leggauss
import facts as R
OUT = 'data/matA/'

def solve_double(q=24, ng=24):
    a0, b = R.a, R.b
    P = list(R.pieces('w'))                    # placeholder, replaced by refaudit's exact partition below
    from data import load
    D = load(); P = [float(x) for x in D.P]
    npc = len(P) - 1
    zc = np.cos(np.pi * (np.arange(q) + .5) / q)[::-1]          # Chebyshev points of the 1st kind in (-1,1)
    X = np.concatenate([(P[i] + P[i + 1]) / 2 + (P[i + 1] - P[i]) / 2 * zc for i in range(npc)])
    gx, gw = leggauss(ng)
    hbrk = sorted(set(float(x) for x in D.P))
    # Lagrange basis on piece i evaluated at points tt (local coordinate): via Chebyshev Vandermonde inverse
    V = Ch.chebvander(zc, q - 1); Vi = np.linalg.inv(V)
    def basis(i, tt):
        z = (2 * tt - P[i] - P[i + 1]) / (P[i + 1] - P[i]); return Ch.chebvander(z, q - 1) @ Vi      # (len(tt), q)
    h = lambda x: R.h(x); W = lambda x: R.W(x); p = lambda x: R.p(x)
    N = npc * q; M = a0 * np.eye(N); rhs = np.zeros(N)
    for k, x in enumerate(X):
        # S_h^T: int_b^1 Y(t)[h(x-t)+h(x+t)]dt, split at the breaks of t -> h(x-t), h(x+t)
        cut = [x - z for z in hbrk] + [z - x for z in hbrk] + [x - b, 1 - x]
        for i in range(npc):
            pts = [P[i]] + sorted(set(c for c in cut if P[i] < c < P[i + 1])) + [P[i + 1]]
            for l, r in zip(pts[:-1], pts[1:]):
                tt = (l + r) / 2 + (r - l) / 2 * gx; ww = (r - l) / 2 * gw
                M[k, i * q:(i + 1) * q] += (ww * (h(x - tt) + h(x + tt))) @ basis(i, tt)
        # rhs: W(x) + int_b^1 W(x-s)p(s)ds
        cut = [x - b, x + b] + hbrk + [x - z for z in hbrk] + [x + z for z in hbrk]
        pts = [hbrk[0]] + sorted(set(c for c in cut if hbrk[0] < c < 1)) + [1.]
        tot = 0.
        for l, r in zip(pts[:-1], pts[1:]):
            s = (l + r) / 2 + (r - l) / 2 * gx; tot += (r - l) / 2 * np.dot(gw, W(x - s) * p(s))
        rhs[k] = W(x) + tot
    Yv = np.linalg.solve(M, rhs)
    coef = [Vi @ Yv[i * q:(i + 1) * q] for i in range(npc)]       # Chebyshev coefficients per piece
    return D, P, coef

def to_arb_pw(D, coef):
    """exact dyadic Chebyshev coefficients -> PW of arb_polys in the local variable z (exact: doubles are dyadic rationals)"""
    from core import PW, arb_poly, arb, fmpq
    polys = []
    for c in coef:
        T = [arb_poly([1]), arb_poly([0, 1])]; z = arb_poly([0, 1])
        while len(T) < len(c): T.append(2 * z * T[-1] - T[-2])
        pol = arb_poly([0])
        for ck, Tk in zip(c, T): pol += Tk * arb(fmpq(*float(ck).as_integer_ratio()))
        polys.append(pol)
    return PW(D.P, polys)

def certify(D, Yt, verbose=True):
    from core import corr, add, even, supnorm, PW, arb, fmpq, arb_poly, clip, merge, ctx
    b, one = D.b, D.one
    hm = D.h.reflect()
    S1 = corr(hm, Yt, b, one)                 # int h(-s) Y(s+x) ds = int Y(t) h(x-t) dt
    S2 = corr(Yt, D.h, b, one)                # int Y(t) h(x+t) dt
    We = even(D.w)                            # W on [-1,-b] u [b,1]
    C = corr(D.p, We, -one, -b)               # tau -> int p(s) W(s+tau) ds ; (W*p)(x) = C(-x)
    Wp = C.reflect()
    r = add(add(add(Yt.scale(D.a), S1), S2), add(D.w, Wp), -1)
    rs = supnorm(r)
    return rs, r

if __name__ == '__main__':
    from flint import ctx
    ctx.prec = 200
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    t0 = time.time(); D, P, coef = solve_double(q); t1 = time.time()
    Yt = to_arb_pw(D, coef)
    rs, r = certify(D, Yt); t2 = time.time()
    from core import fl, up, supnorm, arb, fmpq
    Kp = 4.4493
    # approximant errors (refaudit certify.log, d0=1e-6): |h*-h~|<=4.48e-33, |w*-w~|<=9.41e-32, |a*-a~|<=8.47e-34; |p*-p~|<=K(eps4+(|a*-a~|+2|h*-h~|)|p~|+|h*-h~|) with K=6.5137, |p~|<=5.2829
    Ysup = float(supnorm(Yt)); epp = 6.5137 * (2.63e-43 + (8.47e-34 + 2 * 4.48e-33) * 5.2829 + 4.48e-33)
    extra = (8.47e-34 + 2 * 4.48e-33) * Ysup + 9.41e-32 * (1 + 2.43) + 1.3 * epp      # |A^T-A~^T||Y~| + |W-W~| + |W*p - W~*p~| (|p~|_1<=2.43, |W|<=1.3)
    dY = Kp * (float(rs) + extra) * (1 + 1e-6)
    # values used later
    Yb = Yt.at(D.b); jumps = [(fl(D.P[i]), float(up(Yt.f[i - 1](arb(1)) - Yt.f[i](arb(-1))))) for i in range(1, len(D.P) - 1)]
    print('q=%d: solve %.1fs, certify %.1fs ; sup|r| <= %.3e ; extra %.1e ; => sup|Y-Y~| <= %.3e on [b,1] ; sup|Y~| %.4f ; Y~(b+) = %s'%(q, t1 - t0, t2 - t1, float(rs), extra, dY, Ysup, Yb.str(12)), flush=True)
    print('  jumps of Y~ at its internal breaks:', ' '.join('%.4f:%.1e' % j for j in jumps))
    json.dump(dict(q=q, breaks=[[int(x.p), int(x.q)] for x in D.P], cheb=[[repr(float(c)) for c in cc] for cc in coef], sup_r=float(rs), dY=dY,
                   note='Y~ on piece i = sum_k cheb[i][k] T_k(z), z=(2x-P_i-P_{i+1})/(P_{i+1}-P_i), exact dyadic coefficients; |Y-Y~|<=dY on [b,1] (refaudit K\'=4.4493)',
                   jumps=jumps), open(OUT + 'Y.json', 'w'), indent=0)
