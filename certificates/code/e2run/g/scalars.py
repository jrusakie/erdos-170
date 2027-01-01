# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/scalars.py -- scalar functionals of the gap and excess budgets.
The law-independent scalar functionals of the gap (n0, budB (3.2)) and of the excess (C(t), budB (4.2)) for one filter
shape and one rational half-width dl, as EXACT piecewise polynomials in x (resp. t), plus the second derivatives used by the law bound.

n(x;nu) = n0(x) + 2V int N_x dnu,  with (alpha' = ap, gamma = ap - a1 + a0, c_1 = 1/a0 - ap/a0^2, w = 1/a1 - c_1 >= 0):
 n0 = Tg - ap KW - ap KWp + ap P6h + ap^2 P6p + a1 ap KY - (wb - ap Yb)(Jh + ap Jp) - c_1 [w Phi1 + Phidh + ap Phidp] - a1 (Phih + ap Phip) + G15
 Tg = osc(K*(1-F)), KWp = osc(K*(W*p)), P6g = Psi6g(x) - Psi6g(0), Psi6g = K*corr(Y,g), Jg(x) = (K*gbar)(b) - (K*gbar)(b+x), gbar(y) = int_{max(y,b)}^1 g,
 Phi_g(x) = int_{1-x}^1 Lam(z) (Kt*g)(z) dz (g in {1_[b,1], dh = 1/a0 - h, dp = -1/a0^2 - p}), Phig = Lam (Kt*g), G15 = -gamma sup_{0<z<=x}[Phih + ap Phip - ap KY]_+.
 N_x(z) = -a1 Q^KW_x + Q^Psi5_0 - ap Q^Psi6_0 + a1 ap Q^KY_x - a1 Q^Phi-_x,  Psi5(y) = int KW(r+y) h^(r) dr."""
import sys
sys.path.insert(0, 'code/e2run/g')
from filters import *

class Scalars:
    def __init__(s, R, S, dl, verbose=False):
        t0 = time.time(); s.R, s.S, s.dl = R, S, dl; k = S.phys(dl); s.k = k; b = R.b; one = R.one; c = CUT
        s.V = k['V']; K, Kt = k['K'], k['Kt']; s.lam = LAM
        z0 = fmpq(0)
        # ---- gap functionals on [0, b] (and windows [-c, b+c] for the law part)
        s.KW = conv(R.We, K, -fmpq(3, 50), one + fmpq(3, 50))                       # K*W on [-.06, 1.06]
        TgF = conv(R.omF, K, z0, b); s.Tg = PW(TgF.P, [q - TgF.at(z0) for q in TgF.f])
        KWpF = conv(R.Wp, K, z0, b); s.KWp = PW(KWpF.P, [q - KWpF.at(z0) for q in KWpF.f])
        s.Psi6h = conv(R.Yh, K, -c, b); s.Psi6p = conv(R.Yp, K, -c, b)
        s.P6h = PW(s.Psi6h.P, [q - s.Psi6h.at(z0) for q in s.Psi6h.f]); s.P6p = PW(s.Psi6p.P, [q - s.Psi6p.at(z0) for q in s.Psi6p.f])
        s.KY = conv(R.Ye, K, -c, b + c)
        TH = conv(R.Hbar, K, b, 2 * b); TP = conv(R.Pbar, K, b, 2 * b)
        s.Jh = PW([q - b for q in TH.P], [TH.at(b) - q for q in TH.f]); s.Jp = PW([q - b for q in TP.P], [TP.at(b) - q for q in TP.f])
        # Lambda-weighted: Phig(z) = Lam(z) (Kt*g)(z)
        def lamw(F):
            G, eps = times_exp(refine(F, fmpq(1, 20)), LAM, b, N=30); return scaled(G, R.l0), eps
        s.eps_lam = arb(0)
        def Phi_near(g):                                                              # on [b-2dl, b+c] (zero below b-2dl)
            F = conv(g, Kt, b - 2 * dl, b + c); G, e = lamw(F); s.eps_lam = s.eps_lam.max(e); return G
        s.Phih = Phi_near(R.h); s.Phip = Phi_near(R.p)
        def Phi_int(g):                                                               # Phi_g(x) = int_{1-x}^1 Lam (Kt*g), x in [0,b]
            F = conv(g, Kt, one - b, one); G, e = lamw(F); s.eps_lam = s.eps_lam.max(e)
            A = antider(G); A1 = A.at(one, -1); Ar = shift(A.reflect(), one)         # A(1-x) on [0,b]
            return PW(Ar.P, [A1 - q for q in Ar.f])
        s.Phi1 = Phi_int(R.one01); s.Phidh = Phi_int(R.dh); s.Phidp = Phi_int(R.dp)
        # Psi5g(y) = int g(r) KW(r+y) dr on (-c,c) ; second derivatives for the law part
        s.Psi5h = corr(R.h, s.KW, -c, c); s.Psi5p = corr(R.p, s.KW, -c, c)
        d2 = lambda F: F.der().der()
        s.KW2, s.KY2, s.Psi5h2, s.Psi5p2, s.Psi6h2, s.Psi6p2, s.Phih2, s.Phip2 = [d2(F) for F in (s.KW, s.KY, s.Psi5h, s.Psi5p, s.Psi6h, s.Psi6p, s.Phih, s.Phip)]
        s.t_gap = time.time() - t0
        # ---- excess: C(t) = 1 - K*Fh - ap K*zeta + ap^2 K*(S_p^T Y) on [b,1]
        t1 = time.time()
        s.KFh = conv(R.Fh, K, b, one); s.Kz = conv(R.zeta, K, b, one); s.KSpY = conv(R.SpY, K, b, one)
        s.t_exc = time.time() - t1
        if verbose: print('  Scalars(%s, dl=%.6f): gap %.1f s, excess %.1f s, eps_lam %.1e' % (S.name, float(dl), s.t_gap, s.t_exc, float(s.eps_lam)), flush=True)

    # coefficient PWs of n0 as a polynomial in (a1, ap) [w = 1/a1 - c_1 is replaced by an upper bound wh]:
    # n0 = sum over monomials; returned as list of (fun(a1,ap,wh) -> coefficient, PW)
    def n0_terms(s):
        R = s.R; a0 = R.a0; wb, Yb = R.wb, R.Yb
        T = [(lambda a1, ap, wh: 1, s.Tg), (lambda a1, ap, wh: -ap, s.KW), (lambda a1, ap, wh: -ap, s.KWp),
             (lambda a1, ap, wh: ap, s.P6h), (lambda a1, ap, wh: ap * ap, s.P6p), (lambda a1, ap, wh: a1 * ap, s.KY),
             (lambda a1, ap, wh: -(wb - ap * Yb), s.Jh), (lambda a1, ap, wh: -(wb - ap * Yb) * ap, s.Jp),
             (lambda a1, ap, wh: -(1 / a0 - ap / a0 ** 2) * wh, s.Phi1), (lambda a1, ap, wh: -(1 / a0 - ap / a0 ** 2), s.Phidh),
             (lambda a1, ap, wh: -(1 / a0 - ap / a0 ** 2) * ap, s.Phidp), (lambda a1, ap, wh: -a1, s.Phih), (lambda a1, ap, wh: -a1 * ap, s.Phip)]
        return T

    def n0_vertex(s, a1, ap, wh, lo, hi):
        """exact PW in x on [lo,hi] of n0 without G15, at the point (a1, ap) with w replaced by wh"""
        return lin([(f(arb(a1), arb(ap), arb(wh)), F) for f, F in s.n0_terms()], lo, hi)

if __name__ == '__main__':
    R = RefObjects(); nm = sys.argv[1] if len(sys.argv) > 1 else 'A'; dl = fmpq(int(sys.argv[2]) if len(sys.argv) > 2 else 55, 1000)
    S = Shape(nm); sc = Scalars(R, S, dl, verbose=True); b = R.b
    a1 = fmpq(6283965, 10 ** 7); ga = fmpq(4416, 10 ** 6); ap = a1 + ga - R.aq; c1 = 1 / R.a0 - arb(ap) / R.a0 ** 2; wv = 1 / arb(a1) - c1
    print('ap %.6f  w %.6e  gamma/a0^2 %.6e' % (float(ap), float(wv), float(ga) / float(R.a0) ** 2))
    xs = [fmpq(2, 100), fmpq(5, 100), fmpq(1, 10), fmpq(14, 100), fmpq(15, 100), fmpq(155, 1000), b - fmpq(1, 10 ** 6)]
    names = ['Tg', 'KW', 'KWp', 'P6h', 'P6p', 'KY', 'Jh', 'Jp', 'Phi1', 'Phidh', 'Phidp', 'Phih', 'Phip']
    for x in xs:
        vals = [F.at(x) for _, F in sc.n0_terms()]; coefs = [f(arb(a1), arb(ap), wv) for f, _ in sc.n0_terms()]
        n0 = sum((cc * v for cc, v in zip(coefs, vals)), arb(0))
        print('x %.6f n0 %.6f | ' % (float(x), float(n0)) + ' '.join('%s %.5f' % (nn, float(cc * v)) for nn, cc, v in zip(names, coefs, vals)))
    t = [b, fmpq(2, 10), fmpq(1, 2), fmpq(1)]
    for tt in t:
        C = 1 - sc.KFh.at(tt) - arb(ap) * sc.Kz.at(tt) + arb(ap) ** 2 * sc.KSpY.at(tt); print('t %.4f C %.6f (1-KFh %.6f, Kz %.6f, KSpY %.6f)' % (float(tt), float(C), float(1 - sc.KFh.at(tt)), float(sc.Kz.at(tt)), float(sc.KSpY.at(tt))))
