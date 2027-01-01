# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/bounds.py -- a-priori bounds of the gap and excess budgets ([gapL-01] section 2.3), evaluated in arb ball arithmetic.

 (i)   every value is an arb ball; where an upper bound is meant, the exact upper end of the ball is returned (aup), so the results are rigorous;
 (ii)  window end points and singular positions are exact rationals (fmpq), compared exactly (closed windows);
 (iii) KConsts: Ks1 and the min(crude, sharp) selection of the Kt-family constants are done in arb;
 (iv)  the factors (1 + 1e-9), (1 + 1e-12) and the additive 1e-12 / 1e-300 are superfluous in ball arithmetic and harmless.
Contents:
 * unit-kernel constants of a shape (rigorous: exact polynomials + arb range enclosures),
 * singularity data of the reference functions (jumps of value and of derivative at every break point, sups of |Phi|, |Phi'|, |Phi''| on sub-intervals),
 * D2: bound of |d^2/d delta^2| of a smoothing functional  T(delta) = int G(v; lam delta) Phi(y +- delta v) dv,
 * the k-smoothing bound |Delta|_{L2(I)} <= 2V (A + B (2V)^{-1/4}),
 * the Lipschitz constants of x -> L0_x, t -> E_t and delta -> L0_x, E_t in L2(I),
 * crude delta-uniform bounds of G15 and of the gamma / e-e terms of C_e."""
import sys, bisect
sys.path.insert(0, 'code/e2run/g')
from filters import *
from flint import arb_series

SAFE9 = arb(1 + 1e-9)          # factors >= 1, exact binary numbers (superfluous in arb)
SAFE12 = arb(1 + 1e-12)
ADD12 = arb(1e-12)             # (exact binary number close to 1e-12)
TINY = arb(1e-300)
ZERO = arb(0)

# ------------------------------------------------------------------ rigorous helpers
def aup(x):
    """exact arb point >= every element of the ball x"""
    return arb(x).upper()
def alo(x):
    """exact arb point <= every element of the ball x"""
    return arb(x).lower()
def amax_up(a, b_):
    """an exact arb point >= every element of the balls a and b_"""
    a = aup(a); b_ = aup(b_); return a if a >= b_ else b_
def amin_up(a, b_):
    """the smaller of the two upper ends (an upper bound of min(a, b_))"""
    a = aup(a); b_ = aup(b_); return a if a <= b_ else b_
def amin_lo(a, b_):
    """an exact arb point <= every element of the balls a and b_"""
    a = alo(a); b_ = alo(b_); return a if a <= b_ else b_
def fup(x):
    """float64 number >= every element of the arb ball x (for storing / printing upper bounds)"""
    u = aup(x); f = float(u)
    while arb(f) < u: f = math.nextafter(f, math.inf)
    return f
def fdn(x):
    """float64 number <= every element of the arb ball x (for storing / printing lower bounds)"""
    l = alo(x); f = float(l)
    while arb(f) > l: f = math.nextafter(f, -math.inf)
    return f
def Q_(x):
    """exact rational from an int or fmpq (window ends must be exact)"""
    if isinstance(x, fmpq): return x
    assert isinstance(x, int), 'window end points must be exact rationals'
    return fmpq(x)

def prng(q, a, b_):
    """enclosure of the range of the exact fmpq_poly q on [a,b_] (rationals) via the refaudit rng on the local variable"""
    c = (a + b_) / 2; r = (b_ - a) / 2; Q = toarb(q(fmpq_poly([c, r]))); return rng(Q, 1e-12)

def psup(q, a, b_):
    lo_, hi_ = prng(q, a, b_); return U_(hi_.max(-lo_))

def pl1(q, a, b_, n=2000):
    """upper bound of int_a^b |q| (exact polynomial q) by subdivision and centred-form enclosures"""
    tot = arb(0); Q = toarb(q)
    for i in range(n):
        u = a + (b_ - a) * fmpq(i, n); v = a + (b_ - a) * fmpq(i + 1, n)
        e = enclose(Q, arb(u), arb(v)); tot += e.abs_upper() * arb(v - u)
    return U_(tot)

class KConsts:
    """unit constants of a shape (all rigorous upper bounds, arb exact points)"""
    def __init__(s, S, betamax=fmpq(23, 100)):
        t0 = time.time(); M, K = S.M, S.K; u = fmpq_poly([0, 1]); two = fmpq(2); one = fmpq(1)
        # K (even, >= 0 by filtA (F1)): C2 = int v^2 K, Ck = sup |xi^2 K|, CJ = sup |(xi^2 K)'|
        s.C2K = U_(arb(2 * (K * u * u).integral()(two)))
        s.CkK = psup(K * u * u, fmpq(0), two); s.CJK = psup((K * u * u).derivative(), fmpq(0), two)
        s.supK = psup(K, fmpq(0), two); s.supK1 = psup(K.derivative(), fmpq(0), two)
        s.C1K = U_(arb(2 * (K * u).integral()(two)))                                        # int |v| K
        # M: |M|_1, int |M||v| (subdivision), |M|_2, |M'|_2, |vM|_2, |M(1)|, sup |M|
        s.M1 = pl1(M, -one, one, 4000); s.m1 = pl1(M * u, -one, one, 4000)
        s.M2 = U_(arb((M * M).integral()(one) - (M * M).integral()(-one)).sqrt())
        Md = M.derivative(); s.Md2 = U_(arb((Md * Md).integral()(one) - (Md * Md).integral()(-one)).sqrt())
        s.vM2 = U_(arb((M * M * u * u).integral()(one) - (M * M * u * u).integral()(-one)).sqrt())
        s.Mend = U_(abs(arb(M(one)))); s.supM = psup(M, fmpq(0), one)
        # K_lam family, beta in [0, betamax]: |K_beta(u)| <= cosh(beta) B(u), |d_beta K_beta| <= sinh(beta) B(u), |K_beta'| <= cosh(beta) max_j sup|Ks_j'|
        B = S.B; bm = arb(betamax); ch = bm.cosh(); e2 = (2 * bm).exp()
        s.B0 = U_(arb(B(fmpq(0)))); s.IB = U_(arb(2 * B.integral()(two) - 2 * B.integral()(fmpq(0)))); s.IuB = U_(arb(2 * (B * u).integral()(two))); s.Iu2B = U_(arb(2 * (B * u * u).integral()(two)))
        s.supuB = psup(B * u, fmpq(0), two); s.supu2B = psup(B * u * u, fmpq(0), two)
        s.Ks1 = ZERO
        for q in S.Ks: s.Ks1 = amax_up(s.Ks1, psup(q.derivative(), fmpq(0), two))         # (gapL: max of floats)
        eb = bm.exp()
        # G = Kt_x(v; beta) = e^{-beta v/2} K_beta(|v|),  |v| <= 2
        s.Gt = dict(L1_GBB=U_(4 * e2 * arb(s.IB)), L1_vGB=U_(e2 * arb(s.IuB)), sup_xiGB=U_(e2 * arb(s.supuB)),
                    L1_v2G=U_(eb * ch * arb(s.Iu2B)), sup_xi2G=U_(eb * ch * arb(s.supu2B)),
                    sup_dxi2G=U_(eb * ch * (4 * arb(s.B0) + 4 * (bm / 2 * arb(s.B0) + arb(s.Ks1)))))
        s.Gk = dict(L1_GBB=ZERO, L1_vGB=ZERO, sup_xiGB=ZERO, L1_v2G=s.C2K, sup_xi2G=s.CkK, sup_dxi2G=s.CJK)
        # int M_x cosh(beta v/2) dv <= 1 + |M|_1 (cosh(beta/2) - 1):  int K_lam <= that^2 ; int Kt = int M_x cosh(beta v) <= 1 + |M|_1 (cosh beta - 1)
        s.mKl = U_((1 + arb(s.M1) * ((bm / 2).cosh() - 1)) ** 2); s.mKt = U_(1 + arb(s.M1) * (bm.cosh() - 1))
        # sharper constants of the Kt family from the exact series terms (G = e^{-beta v/2} sum_j beta^{2j}/(2j)! Ks_j(|v|), |v| <= 2, beta <= betamax):
        # per j: a_j = sup u^2|Ks_j|, b_j = sup |(u^2 Ks_j)'|, d_j = sup u|Ks_j|, c_j = int_0^2 u^2 |Ks_j|, e_j = int_0^2 u |Ks_j|, f_j = int_0^2 |Ks_j|
        a, bb_, dd, cc, ee, ff = [], [], [], [], [], []
        for q in S.Ks:
            a.append(arb(psup(q * u * u, fmpq(0), two))); bb_.append(arb(psup((q * u * u).derivative(), fmpq(0), two))); dd.append(arb(psup(q * u, fmpq(0), two)))
            cc.append(arb(pl1(q * u * u, fmpq(0), two, 400))); ee.append(arb(pl1(q * u, fmpq(0), two, 400))); ff.append(arb(pl1(q, fmpq(0), two, 400)))
        # tail j > JMAX: |Ks_j| <= B <= B0, |Ks_j'| <= Mend sup|M| + 2 sup|M| sup|M'| (boundary + interior terms); coefficient <= bm^{2J+2}/(2J+2)! cosh(bm)
        s.supMd = psup(M.derivative(), -one, one); Jn = len(S.Ks)
        # (largest tail coefficient: sum_{j>=Jn} bm^{2j-2}/(2j-2)! <= bm^{2Jn-2}/(2Jn-2)! cosh(bm); a_j, c_j, ... <= 4 B0, b_j <= 4 B0 + 4 sup|Ks_j'|)
        tl = 32 * eb * bm ** (2 * Jn - 2) / arb.fac_ui(2 * Jn - 2) * ch * (arb(s.B0) + arb(s.Mend) * arb(s.supM) + 2 * arb(s.supM) * arb(s.supMd))
        w0 = lambda j: bm ** (2 * j) / arb.fac_ui(2 * j)                 # coefficient of K_beta
        w1 = lambda j: bm ** (2 * j - 1) / arb.fac_ui(2 * j - 1) if j >= 1 else arb(0)     # of d_beta K_beta
        w2 = lambda j: bm ** (2 * j - 2) / arb.fac_ui(2 * j - 2) if j >= 1 else arb(0)     # of d_beta^2 K_beta
        J_ = range(Jn)
        G2 = dict(L1_GBB=2 * eb * sum((w0(j) * cc[j] / 4 + w1(j) * ee[j] + w2(j) * ff[j] for j in J_), arb(0)) + tl,
                  L1_vGB=2 * eb * sum((w0(j) * cc[j] / 2 + w1(j) * ee[j] for j in J_), arb(0)) + tl,
                  sup_xiGB=eb * sum((w0(j) * a[j] / 2 + w1(j) * dd[j] for j in J_), arb(0)) + tl,
                  L1_v2G=2 * eb * sum((w0(j) * cc[j] for j in J_), arb(0)) + tl,
                  sup_xi2G=eb * sum((w0(j) * a[j] for j in J_), arb(0)) + tl,
                  sup_dxi2G=eb * sum((w0(j) * (bb_[j] + bm / 2 * a[j]) for j in J_), arb(0)) + tl)
        s.Gt_crude = dict(s.Gt); s.Gt = {k: amin_up(s.Gt_crude[k], U_(G2[k]) * SAFE12) for k in s.Gt}    # (gapL: min of floats)
        s.time = time.time() - t0
    def report(s):
        """floats rounded UP (display / JSON only)"""
        return dict(C2K=fup(s.C2K), CkK=fup(s.CkK), CJK=fup(s.CJK), supK=fup(s.supK), supK1=fup(s.supK1), C1K=fup(s.C1K), M1=fup(s.M1), m1=fup(s.m1), M2=fup(s.M2),
                    Md2=fup(s.Md2), vM2=fup(s.vM2), Mend=fup(s.Mend), supM=fup(s.supM), B0=fup(s.B0), Ks1=fup(s.Ks1), mKl=fup(s.mKl), mKt=fup(s.mKt),
                    Gt={k: fup(v) for k, v in s.Gt.items()})

class PhiData:
    """singularities and sup data of a reference PW function (0 outside its support): jumps of value / derivative at every break point
    (support end points included), and sups of |Phi|, |Phi'|, |Phi''| on each piece refined to length <= hmax.
    Positions are exact rationals, values are arb (exact upper ends)."""
    def __init__(s, F, hmax=fmpq(1, 100)):
        s.F = F; d1 = F.der(); d2 = d1.der(); s.sing = []
        for i in range(len(F.P)):
            vl = F.f[i - 1](arb(1)) if i > 0 else arb(0); vr = F.f[i](arb(-1)) if i < len(F.f) else arb(0)
            dl_ = d1.f[i - 1](arb(1)) if i > 0 else arb(0); dr = d1.f[i](arb(-1)) if i < len(F.f) else arb(0)
            s.sing.append((F.P[i], U_(abs(vr - vl)), U_(abs(dr - dl_))))
        s.xs = [t[0] for t in s.sing]
        s.cells = []
        for i, q in enumerate(F.f):
            u, v = F.P[i], F.P[i + 1]; k = max(1, int(math.ceil(float((v - u) / hmax))))
            for j in range(k):
                a = u + (v - u) * fmpq(j, k); b_ = u + (v - u) * fmpq(j + 1, k)
                za = arb((a - F.c[i]) / F.r[i]); zb = arb((b_ - F.c[i]) / F.r[i])
                e0 = enclose(q, za, zb); e1 = enclose(d1.f[i], za, zb); e2 = enclose(d2.f[i], za, zb)
                s.cells.append((a, b_, e0.abs_upper(), e1.abs_upper(), e2.abs_upper()))
        s.us = [c[0] for c in s.cells]; s.vs = [c[1] for c in s.cells]
        assert all(s.vs[i] == s.us[i + 1] for i in range(len(s.cells) - 1)) and all(s.xs[i] < s.xs[i + 1] for i in range(len(s.xs) - 1))
        s.lo, s.hi = F.P[0], F.P[-1]; s.cache = {}
    def window(s, a, b_):
        """(sup|Phi|, sup|Phi'_reg|, sup|Phi''_reg|, sum|jumps|, sum|kinks|) over the CLOSED window [a,b_] (exact rationals), as exact arb upper bounds
        (with the factor (1 + 1e-9) and + 1e-300).  Cells meeting [a,b_] and singular points in [a,b_] are counted; outside the support Phi = 0."""
        a = Q_(a); b_ = Q_(b_); key = (a, b_)
        if key in s.cache: return s.cache[key]
        i0 = bisect.bisect_left(s.vs, a); i1 = bisect.bisect_right(s.us, b_)        # cells i0 <= i < i1: v_i >= a and u_i <= b_
        m0 = m1 = m2 = ZERO
        for (u, v, e0, e1, e2) in s.cells[i0:i1]:
            m0 = amax_up(m0, e0); m1 = amax_up(m1, e1); m2 = amax_up(m2, e2)
        j0 = bisect.bisect_left(s.xs, a); j1 = bisect.bisect_right(s.xs, b_)         # singular points in [a, b_]
        J = ZERO; jk = ZERO
        for (x, jv, kv) in s.sing[j0:j1]: J = J + jv; jk = jk + kv
        up = lambda z: aup(z * SAFE9 + TINY)
        out = (up(m0), up(m1), up(m2), up(J), up(jk)); s.cache[key] = out
        return out

def D2(G, data, dl_lo):
    """|T''(delta)| bound for T = int G(v; lam delta) Phi(y - delta v) dv, delta >= dl_lo, given the window data of Phi (PhiData.window); arb"""
    m0, m1, m2, J, jk = data; lam = arb(LAM); d = arb(dl_lo)
    v = lam ** 2 * arb(G['L1_GBB']) * m0 + 2 * lam * (arb(G['L1_vGB']) * m1 + J * arb(G['sup_xiGB']) / d) \
        + arb(G['L1_v2G']) * m2 + jk * arb(G['sup_xi2G']) / d + J * arb(G['sup_dxi2G']) / d ** 2
    return aup(v * SAFE9)

if __name__ == '__main__':
    for nm in (sys.argv[1:] or list(SHAPES)):
        S = Shape(nm, verbose=False); kc = KConsts(S); print(nm, '%.1f s' % kc.time, {k: (round(v, 6) if not isinstance(v, dict) else {kk: round(vv, 4) for kk, vv in v.items()}) for k, v in kc.report().items()}, flush=True)

class RefBounds:
    """delta-independent reference data used by the a-priori bounds (arb exact upper ends)"""
    def __init__(s, R, verbose=True):
        t0 = time.time(); s.R = R; b = R.b; one = R.one
        s.hW = corr(R.h, R.We, fmpq(-17, 100), fmpq(17, 100)); s.pW = corr(R.p, R.We, fmpq(-17, 100), fmpq(17, 100))
        s.pd = {nm: PhiData(F) for nm, F in (('omF', R.omF), ('We', R.We), ('Wp', R.Wp), ('Yh', R.Yh), ('Yp', R.Yp), ('Ye', R.Ye), ('Hbar', R.Hbar), ('Pbar', R.Pbar),
                                            ('h', R.h), ('p', R.p), ('one01', R.one01), ('dh', R.dh), ('dp', R.dp), ('hW', s.hW), ('pW', s.pW), ('Fh', R.Fh), ('zeta', R.zeta), ('SpY', R.SpY))}
        # weighted L2 norms of second derivatives (k-smoothing bound): on [b, 1.17] for W'', Y'' (weight E_m^2), on [b,1] for h'', p'' (weight E_p^2)
        X = fmpq(117, 100); W2 = restrict_to(R.Wfull, b, X).der().der(); Y2 = restrict_to(R.Ye, b, X).der().der(); h2 = R.h.der().der(); p2 = R.p.der().der()
        l0 = R.l0; lam = LAM
        s.NW2 = U_((int_exp(mul(W2, W2), b, X, -lam, b) / l0).sqrt()); s.NY2 = U_((int_exp(mul(Y2, Y2), b, X, -lam, b) / l0).sqrt())
        s.Nh2 = U_((int_exp(mul(h2, h2), b, one, lam, b) * l0).sqrt()); s.Np2 = U_((int_exp(mul(p2, p2), b, one, lam, b) * l0).sqrt())
        # sups of first derivatives
        s.sW1 = sup_abs_on(restrict_to(R.Wfull, b, X).der(), b, X); s.sY1 = sup_abs_on(restrict_to(R.Ye, b, X).der(), b, X)
        s.sh1 = sup_abs_on(R.h.der(), b, one); s.sp1 = sup_abs_on(R.p.der(), b, one)
        s.wb = U_(R.wb); s.Ybabs = U_(abs(R.Yb)); s.pb = U_(R.p.at(b)); s.c1max = U_(1 / R.a0 + arb(fmpq(4679, 10 ** 6)) / R.a0 ** 2)
        # (c1max: c_1 = 1/a0 - alpha'/a0^2 with alpha' >= a1min - a0 = -.0046787736... >= -.004679; unaffected by the box correction)
        s.time = time.time() - t0
        if verbose: print('RefBounds: %.1f s; |E_m W\'\'| %.3f |E_m Y\'\'| %.3f |E_p h\'\'| %.3f |E_p p\'\'| %.3f; sup|W\'| %.3f sup|Y\'| %.3f sup|h\'| %.3f sup|p\'| %.3f'
                          % (s.time, fup(s.NW2), fup(s.NY2), fup(s.Nh2), fup(s.Np2), fup(s.sW1), fup(s.sY1), fup(s.sh1), fup(s.sp1)), flush=True)

# weights (arb; s an exact rational or arb; with the factor (1 + 1e-12))
def Em(R, s):   # e^{-lam(s-b)/2}/sqrt(l0)
    return aup((-arb(LAM) * (arb(s) - arb(R.b)) / 2).exp() / arb(L0Q).sqrt() * SAFE12)
def Ep(R, s):   # sqrt(l0) e^{lam(s-b)/2}
    return aup(arb(L0Q).sqrt() * (arb(LAM) * (arb(s) - arb(R.b)) / 2).exp() * SAFE12)
def Lam(R, s):  # l0 e^{lam(s-b)}
    return aup(arb(L0Q) * (arb(LAM) * (arb(s) - arb(R.b))).exp() * SAFE12)

def norms_E(R, d):
    """|E_m|_{L2(I)}, |E_p|_{L2(I)}, I = [b-d, 1+d] (d exact rational)"""
    bb = arb(R.b); lam = arb(LAM); l0 = arb(L0Q); d = arb(d)
    nm = (((lam * d).exp() - (-lam * (1 - bb + d)).exp()) / (lam * l0)).sqrt(); np_ = (l0 * ((lam * (1 - bb + d)).exp() - (-lam * d).exp()) / lam).sqrt()
    return aup(nm * SAFE12), aup(np_ * SAFE12)

def delta_bound(R, rb, kc, d1, d2, V2, apm):
    """|Delta|_{L2(I)} <= 2V (A + B (2V)^{-1/4}) for every admissible cluster law, delta in [d1,d2], V <= V2, |alpha'| <= apm (d1, d2, apm exact rationals)"""
    lam = arb(LAM); c = CUT; bb = R.b; d = arb(d1); D = d2; apa = arb(apm)
    ec = (lam * arb(c) / 2).exp(); ed = (lam * arb(D) / 2).exp()
    No = rb.NW2 + apa * rb.NY2; Ni = rb.Nh2 + apa * rb.Np2
    # singularities: outer G_o = -W + ap Y (weight E_m, positions in [b - 2D - c, 1 + 2D + c]); inner h^ = h + ap p (weight E_p)
    lo_, hi_ = bb - 2 * D - c, 1 + 2 * D + c                          # exact rationals
    Jo = Ko = Ji = Ki = ZERO
    def emax_m(p): return Em(R, max(p - D - c, bb - D))
    def emax_p(p): return Ep(R, min(p + D + c, 1 + D))
    for (x, J, k) in rb.pd['We'].sing:
        if lo_ <= x <= hi_: Jo = Jo + J * emax_m(x); Ko = Ko + k * emax_m(x)
    for (x, J, k) in rb.pd['Ye'].sing:
        if lo_ <= x <= hi_: Jo = Jo + apa * J * emax_m(x); Ko = Ko + apa * k * emax_m(x)
    for (x, J, k) in rb.pd['h'].sing:
        if lo_ <= x <= hi_: Ji = Ji + J * emax_p(x); Ki = Ki + k * emax_p(x)
    for (x, J, k) in rb.pd['p'].sing:
        if lo_ <= x <= hi_: Ji = Ji + apa * J * emax_p(x); Ki = Ki + apa * k * emax_p(x)
    rd = 1 / d.sqrt()                                                  # delta^{-1/2} at d1
    A = ec / 2 * (ed * arb(kc.M1) * (No + Ni) + rd * arb(kc.M2) * (Ko + Ki) + rd ** 3 * arb(kc.Md2) * (Jo + Ji))
    B = (arb(2) / 3).sqrt() * arb(kc.Mend) / d * (Jo + Ji)
    V = arb(V2); val = 2 * V * (A + B / (2 * V).sqrt().sqrt())
    return aup(val * SAFE9 + ADD12), dict(A=fup(A), B=fup(B))

def lip_gap(R, rb, kc, d1, d2, apm):
    """Lipschitz constants of x -> L0_x and delta -> L0_x in L2(I) (delta in [d1,d2], |alpha'| <= apm); arb"""
    nm, np_ = norms_E(R, d2); d = arb(d1); bb = R.b; apa = arb(apm)
    sm = (rb.sW1 + apa * rb.sY1) * nm + (rb.sh1 + apa * rb.sp1) * np_
    rd = 1 / d.sqrt(); Eb = Ep(R, bb + d2)
    Lx = arb(kc.M1) * sm + apa * rb.pb * Eb * rd * arb(kc.M2)
    Ld = 2 * arb(kc.m1) * sm + 2 * apa * rb.pb * Eb * rd * arb(kc.vM2)
    return aup(Lx * SAFE9), aup(Ld * SAFE9)

def lip_exc(R, rb, kc, d1, d2, apm, t1, t2):
    """Lipschitz constants of t -> E_t and delta -> E_t in L2(I) for t in [t1,t2] (exact rationals); arb"""
    nm, np_ = norms_E(R, d2); d = arb(d1); D = d2; bb = R.b; apa = arb(apm)
    sm = (rb.sW1 + 2 * apa * rb.sY1) * nm + 2 * (rb.sh1 + apa * rb.sp1) * np_
    E1 = Em(R, max(t1 - bb - D, bb - D)) if t2 - bb + D >= bb - D else ZERO         # s = t - b +- D
    E2 = Em(R, max(t1 + bb - D, bb - D)) if t1 + bb - D <= 1 + D else ZERO          # s = t + b +- D
    E3 = Ep(R, min(t2 - bb + D, 1 + D)) if t2 - bb + D >= bb - D else ZERO
    E4 = Ep(R, min(1 - t1 + D, 1 + D)) if (1 - t2 - D <= 1 + D and 1 - t1 + D >= bb - D) else ZERO
    Js = rb.wb * (E1 + E2) + apa * rb.Ybabs * (E1 + E2) + apa * rb.pb * E3 + rb.c1max * E4
    rd = 1 / d.sqrt()
    Lt = arb(kc.M1) * sm + rd * arb(kc.M2) * Js
    Ld = arb(kc.m1) * sm + rd * arb(kc.vM2) * Js
    return aup(Lt * SAFE9), aup(Ld * SAFE9)
