# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""consts.py -- COMPUTER-CHECKED constants (arb + exact rationals) used by the asymptotic (F1) proof and the interface tables.
Writes data/asym/consts.json.  All 'up' values are rigorous upper bounds, 'lo' rigorous lower bounds.

  E_X        sup_{|x|>=X} x^4 |m(x)|                                   (exact far-field form, core.EX)
  mu_j(X)    int_{-X}^{X} |x|^j |m(x)| dx, j = 0..4                      (cells of width h, Taylor sup bound per cell)
  C_j        int_R |x|^j |m|, j = 0,1,2  (= mu_j(X) + 2 E_X / ((3-j) X^(3-j)))
  alpha_i, beta_i (y0)   sup_{y>=y0} |A^(i)(y)| y^(4+i), |B^(i)(y)| y^(4+i), i = 0..3
  Alow(y0)   inf_{y>=y0} A(y) y^4
  m0         m(0) = sup|m| = (1/pi) int_0^1 f   (f >= 0 because q >= 1 > 0 on [0,1], checked here by interval arithmetic)
usage: consts.py [X=100] [y0=300] [h=1/32]"""
import sys, json, math
from fractions import Fraction as Fr
sys.path.insert(0, 'code/asym')
import core
from core import arb, up, lo, A_
def check_q_positive(n=4000):
    worst = None
    for i in range(n):
        b = arb(2 * i + 1) / (2 * n) + arb(0, math.nextafter(1.0 / (2 * n), math.inf))
        v = arb(0)
        for cf in reversed(core.QF): v = v * b + A_(cf)
        l = lo(v); worst = l if worst is None else min(worst, l)
    return worst
def abs_moments(X, h):
    M = core.m_G(); n = int(round(X / h)); assert abs(n * h - X) < 1e-12
    mu = [arb(0)] * 5
    sups = []
    for k in range(n):
        a, b = k * h, (k + 1) * h
        s = M.cell_sup(0, a, b); sups.append(s)
        for j in range(5): mu[j] = mu[j] + arb(s) * arb(b)**j
    return [up(2 * arb(h) * v) for v in mu], sups
def main(X=100, y0=300, h=1 / 32):
    out = dict(X=X, y0=y0, h=h)
    out['q_min_lower'] = check_q_positive()
    assert out['q_min_lower'] > 0
    E = core.EX(X); out['E_X'] = up(E)
    mus, _ = abs_moments(X, h); out['mu_abs'] = mus
    out['C0'] = up(arb(mus[0]) + 2 * E / (3 * arb(X)**3)); out['C1'] = up(arb(mus[1]) + E / arb(X)**2); out['C2'] = up(arb(mus[2]) + 2 * E / arb(X))
    out['alpha'] = [up(A_(core.alpha(i, y0))) for i in range(4)]
    out['beta'] = [up(core.beta(i, y0)) for i in range(4)]
    out['Alow'] = lo(A_(core.A_lower_scaled(y0)))
    out['beta_100'] = [up(core.beta(i, 100)) for i in range(2)]; out['Alow_100'] = lo(A_(core.A_lower_scaled(100)))      # the same on [100, oo)
    m0 = sum(core.F[i] / (i + 1) for i in range(len(core.F)))       # int_0^1 f
    out['m0'] = up(A_(m0) / core.PI); out['m0_lo'] = lo(A_(m0) / core.PI)
    # tails: int_{|x|>X} |x|^j |m| <= 2 E_X / ((3-j) X^(3-j))
    out['tail_abs'] = [up(2 * E / ((3 - j) * arb(X)**(3 - j))) for j in range(3)]
    # E_Y for a few more Y (used by region A tails and the H2 bound)
    out['E_more'] = {str(Y): up(core.EX(Y)) for Y in (20, 50, 100, 200, 300, 400, 800)}
    # exact data for the record
    out['f0'] = [str(v) for v in core.F0]; out['f1'] = [str(v) for v in core.F1]
    return out
if __name__ == '__main__':
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 100; y0 = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    h = float(Fr(sys.argv[3])) if len(sys.argv) > 3 else 1 / 32
    o = main(X, y0, h)
    json.dump(o, open('data/asym/consts.json', 'w'), indent=1)
    for k, v in o.items():
        if k not in ('f0', 'f1'): print(k, v)
