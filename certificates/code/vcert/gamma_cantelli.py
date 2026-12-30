# Erdos Problem 170, certificate package.  Piece vcert: Section 4, data (D1)-(D10); verify.py group(s): data.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""vcert / gamma_cantelli.py -- repair attempt for 'a1 + gamma <= .632812' (iface-01 1.3 / round2-spec 1), exact rationals.
The Markov tail P(y>=s) <= E(y-xc)^2/(s-xc)^2 of iface (and of gamma_joint.py) gives max_box (a1+gamma) = .63281244667 > .632812.
Here the tail is replaced by the one-sided Chebyshev (Cantelli) bound, valid for s > mean:
     P(y >= s) <= Var/(Var + (s-m)^2),  Var = M2 - (m-xc)^2,  M2 = E_eta (y-xc)^2 <= m2(.05)/low0(.05),  m = E_eta y in [m_lo, m_hi].
     (s-m)^2 - (m-xc)^2 = (s - xc)(s + xc - 2m), so the bound is  [M2 - (m-xc)^2] / [M2 + (s-xc)(s+xc-2m)];
     rigorous upper bound: numerator with min_{m in I}(m-xc)^2, denominator with m = m_hi (both positive).
m_hi = m1(.05)/low0(.05) (int_[0,.05] x dmu <= m1), m_lo = max(0, v)/up0(.05) (int_[0,.05) x dmu >= v, functional ('p2',0,.05,0,1,0)).
"""
import sys; sys.path.insert(0, 'code/lib'); import dataio
from fractions import Fraction as Q
import importlib.util, sys
spec = importlib.util.spec_from_file_location('gj', 'code/vcert/gamma_joint.py'); gj = importlib.util.module_from_spec(spec); spec.loader.exec_module(gj)
C = gj.C; boxes = gj.boxes; val = gj.val

def m1_hi(l):
    k = ('p2', 0, 0.05, 0.0, -1.0, 0.0); return -val(k, l)
def m1_lo(l):
    k = ('p2', 0, 0.05, 0.0, 1.0, 0.0); return max(Q(0), val(k, l))

def cantelli(s_lo, l):
    L05 = gj.low0(0.05, l); U05 = gj.up0(0.05, l)
    M2b, xc, _ = gj.m2(0.05, l); M2 = M2b / L05
    mhi = m1_hi(l) / L05; mlo = m1_lo(l) / U05
    assert s_lo > mhi
    # min over m in [mlo, mhi] of (m - xc)^2
    dmin = Q(0) if mlo <= xc <= mhi else min((mlo - xc) ** 2, (mhi - xc) ** 2)
    num = M2 - dmin
    den = M2 + (s_lo - xc) * (s_lo + xc - 2 * mhi)
    assert num > 0 and den > 0
    # the true bound is increasing in s? we use s_lo <= s: Var/(Var+(s-m)^2) decreases in s for s > m, so s_lo gives an upper bound
    return num / den, (float(mlo), float(mhi), float(xc), float(M2))

def run():
    s1_lo = Q(18, 100) - gj.B_HI; s2_lo = Q(20, 100) - gj.B_HI
    grid_u = sorted(set(k[1] for k in C if k[0] == 'mu' and k[3] == -1.0 and k[2] == 0.16 and k[1] > 0))
    best_g = best_a = Q(0)
    for l in boxes:
        name = l.split('/')[-1][:-4]
        P1m, _ = gj.tails(s1_lo, l, grid_u); P2m, _ = gj.tails(s2_lo, l, grid_u)
        P1c, info1 = cantelli(s1_lo, l); P2c, info2 = cantelli(s2_lo, l)
        P1 = min(P1m, P1c); P2 = min(P2m, P2c)
        def incr(x1, x2):
            c = []
            for D in (0.04, 0.16):
                ca, va = gj.close_up(x2, D, l); cb, vb = gj.close_lo(x1, D, l); c.append((ca - cb) * gj.up0(D, l) + va - vb)
            w = gj.upw(0.05, x2, l)
            if w is not None: c.append(w)
            return min(c)
        M1 = incr(0.18, 0.2); M2 = incr(0.2, 0.22)
        U18 = min(ca * gj.up0(D, l) + va for D in (0.04, 0.16) for ca, va in [gj.close_up(0.18, D, l)])
        g = gj.upw(0.05, 0.18, l) + P1 * M1 + P2 * M2
        a = U18 + P1 * M1 + P2 * M2
        best_g = max(best_g, g); best_a = max(best_a, a)
        print('%s  P1: Markov/table %.6f Cantelli %.6f   P2: %.6f / %.6f   gamma <= %.9f   a1+gamma <= %.9f   (mean in [%.5f,%.5f], xc %.5f, M2 %.4e)'
              % (name, P1m, P1c, P2m, P2c, g, a, *info1))
    print('with Cantelli: max gamma <= %.12f (<= .004416: %s)   max a1+gamma <= %.12f (<= .632812: %s)' % (best_g, best_g <= Q('0.004416'), best_a, best_a <= Q('0.632812')))

if __name__ == '__main__':
    run()
