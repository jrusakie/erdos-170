# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""regionA.py -- COMPUTER-CHECKED part (V1) of the asymptotic (F1) proof: u in [0, U_A], all c >= c0.

Inequality checked on every u-cell ([asym-01], section 3.2):
    kappa_A * K1inf_lo(u) / Z1hi(c0)^2  >=  coefA * H2_up(u) / (c0^2 Z1lo(c0)^2),
    kappa_A = 1.3 - e^{.11 U_A/c0},   coefA = .3*24 + e^{.11 U_A/c0} * .5005044 * .0484,
where K1inf = G_{f^2} (lower bound per cell: quadratic Taylor at the midpoint, arb) and H2(u) = int |m(x)| x^2 |m(u-x)| dx
(upper bound per cell: discrete convolution of cell sups of |m| and x^2|m|, float64 sums of nonnegative terms with an a-priori
relative bound 2 n 2^-53, plus the analytic tail |x| > L).  Monotonicity in c (all terms) makes c = c0 the worst case.
Writes data/asym/regionA.json (+ .npz with the per-cell arrays).
usage: regionA.py c0 [U_A=400] [h=1/8] [L=800]"""
import sys, json, math, time
import numpy as np
from fractions import Fraction as Fr
sys.path.append('code/refaudit')
import reductions as rb
sys.path.insert(0, 'code/asym')
import core
from core import arb, up, lo
U = 2.0**-53
def z1_bounds(c, C):
    """|Z1 - 1| <= (12/c^2)(mu2 + 2 E_X/X) + 16 E_X/(3 c^3)   (c/2 >= X); returns (Z1lo, Z1hi) as floats (rigorous)"""
    X = C['X']; E = arb(C['E_X']); c = arb(c)
    eps = 12 / c**2 * (arb(C['mu_abs'][2]) + 2 * E / X) + 16 * E / (3 * c**3)
    return lo(1 - eps), up(1 + eps), up(eps)
def k1inf_cells(UA, h):
    K = core.k_G(); n = int(round(UA / h))
    return np.array([K.cell_min(0, j * h, (j + 1) * h) for j in range(n)])
def m_cell_sups(Lmax, h):
    M = core.m_G(); n = int(math.ceil(Lmax / h))
    return np.array([M.cell_sup(0, k * h, (k + 1) * h) for k in range(n)])
def h2_cells(UA, h, L, C, S=None):
    """upper bounds of H2 on u-cells [jh,(j+1)h], j < UA/h"""
    NU = int(round(UA / h)); NL = int(round(L / h)); NS = NL + NU + 2
    if S is None: S = m_cell_sups(NS * h, h)
    Sfull = np.concatenate([S[::-1], S])                       # index i <-> cell [(i - NS) h, (i - NS + 1) h]
    k = np.arange(-NL, NL); xmax = np.maximum(np.abs(k * h), np.abs((k + 1) * h))
    T = xmax**2 * Sfull[k + NS] * (1 + 4 * U)                  # sup_{cell k} x^2|m|, k = -NL..NL-1
    # for u-cell j and x-cell k, u - x lies in cells j-k-1 and j-k: Smax[d] = max(S[d-1], S[d]) indexed by d = j - k
    Sm = np.maximum(Sfull[:-1], Sfull[1:])                     # Sm[i] = max(Sfull[i], Sfull[i+1]) <-> cells (i-NS), (i-NS+1)
    # want for each j: sum_k T[k] * max(S_{j-k-1}, S_{j-k}) = sum_k T[k] * Sm[j-k-1+NS]
    conv = rb.convolve(T, Sm)                                  # conv[p] = sum_k T[kk] Sm[p - kk], kk = k + NL
    j = np.arange(NU); p = j - 1 + NS + NL                     # (j-k-1+NS) + (k+NL) = j - 1 + NS + NL
    H = h * conv[p]
    nterm = len(T)
    H = H * (1 + 2 * (nterm + 4) * U)                          # products and sums of nonnegative floats
    # tail |x| > L: x^2|m(x)| <= E_L / x^2, |u - x| >= |x| - UA >= L - UA, |m(u-x)| <= E_{L-UA}/(|x|-UA)^4
    EL = arb(core.EX(L).mid() + core.EX(L).rad()); ELU = core.EX(L - UA)
    tail = up(2 * EL * ELU / (3 * arb(L)**2 * arb(L - UA)**3))
    return np.nextafter(H + tail, np.inf), tail, S
def main(c0, UA=400, h=1 / 8, L=800):
    C = json.load(open('data/asym/consts.json'))
    t0 = time.time()
    Kl = k1inf_cells(UA, h / 2)                                   # finer cells for K1inf
    Kl = np.minimum(Kl[0::2], Kl[1::2])                           # back to cells of width h
    t1 = time.time()
    H, tail, S = h2_cells(UA, h, L, C)
    t2 = time.time()
    Z1lo, Z1hi, epsZ = z1_bounds(c0, C)
    e = arb('0.11') * arb(UA) / arb(c0); kap = arb('1.3') - e.exp(); coef = arb('0.3') * 24 + e.exp() * arb('0.5005044') * arb('0.0484')
    kapA = lo(kap); coefA = up(coef)
    lhs = kapA * Kl / Z1hi**2 * (1 - 4 * U)
    rhs = coefA * H / (c0**2 * Z1lo**2) * (1 + 4 * U)
    ok = bool(np.all(Kl > 0) and np.all(lhs > rhs))
    ratio = lhs / rhs; j = int(np.argmin(ratio))
    res = dict(c0=c0, U_A=UA, h=h, L=L, ok=ok, kappa_A=kapA, coefA=coefA, Z1lo=Z1lo, Z1hi=Z1hi, epsZ=epsZ,
               min_K1inf_lo=float(Kl.min()), at=float(np.argmin(Kl) * h), min_ratio=float(ratio[j]), ratio_at=float(j * h),
               H2_at_UA=float(H[-1]), K1inf_lo_at_UA=float(Kl[-1]), tail=tail, t_K=t1 - t0, t_H=t2 - t1,
               ratio_by_range={'%d-%d' % (a, b): float(ratio[int(a / h):int(b / h)].min()) for a, b in [(0, 10), (10, 40), (40, 100), (100, 200), (200, 300), (300, UA)]})
    np.savez('data/asym/regionA_c%g.npz' % c0, K1inf_lo=Kl, H2_up=H, S=S)
    json.dump(res, open('data/asym/regionA_c%g.json' % c0, 'w'), indent=1)
    print(json.dumps(res, indent=1))
    return res
if __name__ == '__main__':
    c0 = float(sys.argv[1]); UA = float(sys.argv[2]) if len(sys.argv) > 2 else 400
    h = float(Fr(sys.argv[3])) if len(sys.argv) > 3 else 1 / 8; L = float(sys.argv[4]) if len(sys.argv) > 4 else 800
    main(c0, UA, h, L)
