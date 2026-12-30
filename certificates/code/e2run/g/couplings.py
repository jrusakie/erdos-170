# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/couplings.py -- couplings of the gap and excess budgets.
Exact Gram data of the couplings L0_x (gap, budB (3.3) without the k-smoothing Delta) and E_t (excess, budB (4.2)).

Both are affine in ap = alpha':  L0_x = A_x + ap B_x,  E_t = EA_t + ap EB_t, with (E_m = e^{-lam(s-b)/2}/sqrt(l0), E_p = sqrt(l0) e^{lam(s-b)/2}, s in I = [b-dl, 1+dl])
  A_x = -E_m [U(s-x) - U(s)] + E_p [H(s+x) - H(s)],     B_x = E_m [UY(s-x) - UY(s)] + E_p [P(s+x) - P(s)],
  U = M*W_c, UY = M*Y_c, H = M*h_c, P = M*p_c;
  EA_t = E_m [1/m - MW(t-s)] + E_p [Mh(t-s) + Mh(t+s)],   EB_t = E_m [MY(t-s) + MY(s-t)] + E_p [Mp(t-s) + Mp(t+s)],   MW = M*W, MY = M*Y, Mh = M*h, Mp = M*p.
phi1 = p1m E_m + p1p E_p, phi2 = gm E_m + gp E_p on [b,1] (common.py).  Every inner product is an integral of (polynomial) x (1, e^{+-lam(s-b)})
over the pieces of an exact common partition; the exponentials are replaced by Taylor polynomials of degree NEXP on each piece (remainder
bounded below and added to every entry)."""
import sys
sys.path.insert(0, 'code/e2run/g')
from filters import *
NEXP = 34
MSTAR = fmpq(1561017821103299203438135867850355403582, 10 ** 39)        # m* (data/refaudit/ref.json), 1/m enters E_t

class Couplings:
    def __init__(s, R, S, dl, k=None, verbose=False):
        t0 = time.time(); s.R, s.S, s.dl = R, S, dl; k = k or S.phys(dl); M = k['M']; b = R.b; one = R.one; s.k = k
        s.I = (b - dl, one + dl)
        s.U = conv(R.W_c, M, b - dl, one + dl); s.UY = conv(R.Y_c, M, b - dl, one + dl)
        s.H = conv(R.h_c, M, b - dl, one + dl + b); s.P = conv(R.p_c, M, b - dl, one + dl + b)
        e = one - b + dl
        s.MW = conv(R.We, M, -e, e); s.MY = conv(R.Ye, M, b - dl, e); s.Mh = conv(R.h, M, b - dl, one + dl); s.Mp = conv(R.p, M, b - dl, one + dl)
        s.invm = arb(1) / arb(MSTAR)
        s.l0 = R.l0; s.t_build = time.time() - t0
        # sup bounds of the ingredients (for the exponential-remainder term)
        s.sups = {nm: supnorm(F) for nm, F in (('U', s.U), ('UY', s.UY), ('H', s.H), ('P', s.P), ('MW', s.MW), ('MY', s.MY), ('Mh', s.Mh), ('Mp', s.Mp))}
        s.phisup = max(float(supnorm(F)) for F in (R.p1m, R.p1p, R.gm, R.gp))
        if verbose: print('  Couplings(%s, dl=%.6f): build %.1f s; pieces U %d H %d MW %d Mh %d' % (S.name, float(dl), s.t_build, len(s.U.f), len(s.H.f), len(s.MW.f), len(s.Mh.f)), flush=True)

    def _gram(s, fm, fp, gm_, gp_):
        """fm, fp: lists of two PW each (the E_m and E_p parts of the two vectors X = fm[0] E_m + fp[0] E_p, Y = fm[1] E_m + fp[1] E_p) on I;
        returns <X,X>, <X,Y>, <Y,Y>, <X,phi1>, <X,phi2>, <Y,phi1>, <Y,phi2> as arb balls (exponential remainders included)"""
        R = s.R; b = R.b; one = R.one; lo_, hi_ = s.I
        phis = (R.p1m, R.p1p, R.gm, R.gp)
        P = clip(merge(*([F.P for F in fm + fp] + [F.P for F in phis] + [[b, one]])), lo_, hi_)
        Fm = [F.restrict(P) for F in fm]; Fp = [F.restrict(P) for F in fp]; Ph = [F.restrict(P) for F in phis]
        lam = arb(LAM); l0 = s.l0; acc = [arb(0)] * 7; remtot = arb(0)
        for j in range(len(P) - 1):
            c = arb((P[j] + P[j + 1]) / 2); r = arb((P[j + 1] - P[j]) / 2)
            Tm, rem = exp_poly(-lam * r, NEXP); Tp, _ = exp_poly(lam * r, NEXP)
            em = (-lam * (c - arb(b))).exp() / l0; ep = (lam * (c - arb(b))).exp() * l0
            Tm = Tm * em; Tp = Tp * ep
            a0m, a1m = Fm[0].f[j], Fm[1].f[j]; a0p, a1p = Fp[0].f[j], Fp[1].f[j]
            polys = [a0m * a0m * Tm + a0m * a0p * 2 + a0p * a0p * Tp,
                     a0m * a1m * Tm + (a0m * a1p + a0p * a1m) + a0p * a1p * Tp,
                     a1m * a1m * Tm + a1m * a1p * 2 + a1p * a1p * Tp]
            inside = P[j] >= b and P[j + 1] <= one
            if inside:
                pm1, pp1, pm2, pp2 = Ph[0].f[j], Ph[1].f[j], Ph[2].f[j], Ph[3].f[j]
                for am, ap_ in ((a0m, a0p), (a1m, a1p)):
                    polys.append(am * pm1 * Tm + (am * pp1 + ap_ * pm1) + ap_ * pp1 * Tp)
                    polys.append(am * pm2 * Tm + (am * pp2 + ap_ * pm2) + ap_ * pp2 * Tp)
            else:
                polys += [arb_poly([0])] * 4
            for i, q in enumerate(polys):
                I_ = q.integral(); acc[i] += (I_(arb(1)) - I_(arb(-1))) * r
            remtot += rem * (lam * r).exp() * 2 * r * (em + ep)
        # remainder: |exp - Taylor| <= rem e^{lam r} relative; integrands bounded by S^2 with S = sup of the coefficient functions (<= Ssup)
        return acc, U_(remtot)

    def gram_gap(s, x):
        U, UY, H, P = s.U, s.UY, s.H, s.P
        lo_, hi_ = s.I; Pc = lambda F, G: clip(merge(F.P, G.P), lo_, hi_)
        Us = shift(U, x); dU = sub(Us, U, Pc(Us, U)); UYs = shift(UY, x); dUY = sub(UYs, UY, Pc(UYs, UY))
        Hs = shift(H, -x); dH = sub(Hs, H, Pc(Hs, H)); Ps = shift(P, -x); dP = sub(Ps, P, Pc(Ps, P))
        acc, rem = s._gram([scaled(dU, -1), dUY], [dH, dP], None, None)
        Ssup = 2 * max(float(s.sups[k_]) for k_ in ('U', 'UY', 'H', 'P')); err = U_(rem * arb(Ssup) * arb(max(Ssup, s.phisup)) * 4)
        return dict(zip(('AA', 'AB', 'BB', 'A1', 'A2', 'B1', 'B2'), acc)), err

    def gram_exc(s, t):
        R = s.R; lo_, hi_ = s.I
        MWr = shift(s.MW.reflect(), t)                  # MW(t - s) as a function of s
        MYr = shift(s.MY.reflect(), t); MYs = shift(s.MY, t)            # MY(t - s), MY(s - t)
        Mhr = shift(s.Mh.reflect(), t); Mhs = shift(s.Mh, -t)           # Mh(t - s), Mh(t + s)
        Mpr = shift(s.Mp.reflect(), t); Mps = shift(s.Mp, -t)
        one_m = const_pw(s.invm, lo_, hi_)
        Am = lin([(1, one_m), (-1, MWr)], lo_, hi_); Ap = lin([(1, Mhr), (1, Mhs)], lo_, hi_)
        Bm = lin([(1, MYr), (1, MYs)], lo_, hi_); Bp = lin([(1, Mpr), (1, Mps)], lo_, hi_)
        acc, rem = s._gram([Am, Bm], [Ap, Bp], None, None)
        Ssup = float(s.invm) + 2 * max(float(s.sups[k_]) for k_ in ('MW', 'MY', 'Mh', 'Mp')); err = U_(rem * arb(Ssup) * arb(max(Ssup, s.phisup)) * 4)
        return dict(zip(('AA', 'AB', 'BB', 'A1', 'A2', 'B1', 'B2'), acc)), err

def Qstar(G, ap, r, m1, m2):
    """Q*(A + ap B) from the Gram data (arb), (r, m1, m2) the share"""
    ap = arb(ap); c1 = G['A1'] + ap * G['B1']; c2 = G['A2'] + ap * G['B2']; nn = G['AA'] + 2 * ap * G['AB'] + ap * ap * G['BB']
    rem2 = nn - c1 * c1 - c2 * c2
    return c1 * c1 / (4 * (r + m1)) + c2 * c2 / (4 * (r + m2)) + rem2 / (4 * r), c1, c2, rem2, nn

if __name__ == '__main__':
    R = RefObjects(); nm = sys.argv[1] if len(sys.argv) > 1 else 'A'; dl = fmpq(int(sys.argv[2]) if len(sys.argv) > 2 else 55, 1000)
    S = Shape(nm); C = Couplings(R, S, dl, verbose=True); b = R.b
    rG, m1G, m2G = arb(fmpq(1, 100)), arb(fmpq(1, 2)), arb(fmpq(1, 5)); rE, m1E, m2E = arb(fmpq(894, 10 ** 5)), arb(fmpq(3, 10)), arb(fmpq(1, 20))
    a1 = fmpq(6283965, 10 ** 7); ga = fmpq(4416, 10 ** 6); ap = a1 + ga - R.aq
    for x in [fmpq(2, 100), fmpq(1, 10), fmpq(15, 100), b - fmpq(1, 10 ** 6)]:
        t1 = time.time(); G, err = C.gram_gap(x); Q, c1, c2, rem2, nn = Qstar(G, ap, rG, m1G, m2G)
        print('x %.6f: c1 %.4f c2 %.4f rem %.4f |L0| %.4f Q* %.5f gamma Q* %.6f  err %.1e  (%.2f s)' % (float(x), float(c1), float(c2), float(rem2.sqrt()), float(nn.sqrt()), float(Q), float(Q) * float(ga), float(err), time.time() - t1), flush=True)
    a1e = fmpq(621922, 10 ** 6); ape = a1e - R.aq
    for t in [b, fmpq(2, 10), fmpq(5, 10), fmpq(1)]:
        t1 = time.time(); G, err = C.gram_exc(t); Q, c1, c2, rem2, nn = Qstar(G, ape, rE, m1E, m2E)
        print('t %.6f: c1 %.4f c2 %.4f rem %.4f |E| %.4f Q*_e %.4f e0 Q* %.6f err %.1e (%.2f s)' % (float(t), float(c1), float(c2), float(rem2.sqrt()), float(nn.sqrt()), float(Q), float(Q) * 5.9053e-4, float(err), time.time() - t1), flush=True)
