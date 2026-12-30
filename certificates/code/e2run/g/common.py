# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/common.py -- reference objects for the certificate of the gap and excess budgets for large variance.

Everything is ball arithmetic (python-flint arb) on EXACT piecewise polynomials (refaudit's PW class, code/refaudit/core.py), built from the
certified approximants of refaudit (h~, w~, p~, W~) and the certified Y~ of ref2 (code/ref2: Ytilde.json + its exact continuation to [1,1.2]).
The transfer to the exact objects (|exact - approximant| <= 3.5e-25 for every function and the first two derivatives used, refaudit-01 3;
|Y* - Y~| <= 1.41e-25 on [b,1.2], ref2-01) is accounted for by one global slack ([fix3g-01] 2.5)."""
import sys, time, json, math, bisect
REF2 = 'code/ref2'
if REF2 not in sys.path: sys.path.insert(0, REF2)
from ycert import *                        # Ref, load_Y, rhs_pw, restrict_to, concat, at, int_exp, sup_abs, l1_upper, PW, corr, add, mul, ...
from flint import fmpq_poly
ctx.prec = 400
DAT = 'data/e2run/'          # e2run: outputs only (the per-delta inputs are read from data/fix3g/, see assemble.py)
LAM = 4; L0Q = fmpq(11, 200); THETA = fmpq(19, 20); CUT = fmpq(1, 20)          # lambda, l0 = .055, theta = .95, cluster cut c = .05

def q2s(q): return '%s/%s' % (q.p, q.q)
def fq(x): n, d = float(x).as_integer_ratio(); return fmpq(n, d)
def U_(x): return arb(x).upper()
def L_(x): return arb(x).lower()

# ------------------------------------------------------------------ small PW helpers
def shift(F, s):
    """G(y) = F(y - s): same polynomials, break points moved by +s (s exact rational)"""
    return PW([q + s for q in F.P], list(F.f))

def scaled(F, k):
    return PW(F.P, [q * k for q in F.f])

def const_pw(k, a, b_):
    return PW([a, b_], [arb_poly([arb(k)])])

def sub(F, G, P=None): return add(F, G, -1, P)

def lin(terms, lo=None, hi=None):
    """sum_k c_k F_k on the merged partition (clipped to [lo,hi] when given); terms = [(c,F)]"""
    P = merge(*[F.P for _, F in terms])
    if lo is not None: P = clip(P, lo, hi)
    out = [arb_poly([0])] * (len(P) - 1)
    for c, F in terms:
        G = F.restrict(P); out = [u + v * arb(c) for u, v in zip(out, G.f)]
    return PW(P, out)

def restrictP(F, P):
    """F re-expanded on the partition P (P must refine F's partition inside F's support; zero outside)"""
    return F.restrict(P)

def conv(Phi, G, lo, hi):
    """(G * Phi)(t) = int G(u) Phi(t-u) du for t in [lo,hi], as an exact PW in t.  Uses corr(Phi, G~)(-t) with G~(u)=G(-u)."""
    C = corr(Phi, G.reflect(), -hi, -lo); return C.reflect()

def kexp(G, Phi, lo, hi):
    """(int G(u) Phi(t+u) du)(t) = corr-type smoothing: for even G equal to conv; t in [lo,hi]"""
    return conv(Phi, G.reflect(), lo, hi)

def antider(F):
    """A(y) = int_{P0}^y F, continuous PW on F's partition"""
    out = []; acc = arb(0)
    for q, r in zip(F.f, F.r):
        I = q.integral() * arb(r); I = I - I(arb(-1)); out.append(I + acc); acc = acc + I(arb(1))
    return PW(F.P, out)

def tail_int(F):
    """Gbar(y) = int_y^{P_last} F for y in [P0, P_last]"""
    A = antider(F); tot = A.at(F.P[-1], -1); return PW(A.P, [tot - q for q in A.f])

def exp_taylor(kap, c, r, N=30):
    """(poly T, rem) with |exp(kap*(c + r z) - kap*b) - T(z)| <= rem for |z| <= 1 is NOT used; see exp_piece"""
    raise NotImplementedError

def exp_poly(kr, N):
    """Taylor polynomial of exp(kr*z) in z (degree N) and the bound of the remainder on |z| <= 1"""
    kr = arb(kr); T = arb_poly([0]); term = arb(1)
    for k in range(N + 1): T += arb_poly([0] * k + [term]); term = term * kr / (k + 1)
    rem = abs(kr) ** (N + 1) / arb.fac_ui(N + 1) * abs(kr).exp()
    return T, rem

def times_exp(F, kap, x0, N=30, maxrad=None):
    """F(y) * exp(kap*(y - x0)) approximated piece by piece by F * Taylor_N; returns (PW, relative remainder bound eps) such that
    |exp(...) - approx factor| <= eps * exp(...) on each piece (so |true - PW| <= eps * |F| * exp(...))"""
    out = []; eps = arb(0)
    for q, c, r in zip(F.f, F.c, F.r):
        T, rem = exp_poly(arb(kap) * arb(r), N); fac = (arb(kap) * (arb(c) - arb(x0))).exp(); out.append(q * T * fac)
        eps = eps.max(rem * (abs(arb(kap) * arb(r))).exp())          # rem relative to the smallest value exp(-|kap r|) of exp(kap r z)
    return PW(F.P, out), U_(eps)

def refine(F, h):
    """split every piece of F longer than h (exact rationals)"""
    P = [F.P[0]]
    for u, v in zip(F.P[:-1], F.P[1:]):
        k = max(1, int(math.ceil(float((v - u) / h))))
        for i in range(1, k + 1): P.append(u + (v - u) * fmpq(i, k))
    return F.restrict(P)

def rng_on(F, a, b_, tol=1e-14):
    """(min, max) enclosures of the PW F on [a,b_] (exact rationals); pieces outside the support count as 0 only if [a,b_] leaves the support"""
    _, g = rngPW(F, a, b_, tol=tol)
    lo_, hi_ = g
    if a < F.P[0] or b_ > F.P[-1]: lo_ = lo_.min(arb(0)); hi_ = hi_.max(arb(0))
    return lo_, hi_

def sup_abs_on(F, a, b_):
    lo_, hi_ = rng_on(F, a, b_); return U_(hi_.max(-lo_))

# ------------------------------------------------------------------ reference objects
class RefObjects:
    def __init__(s, verbose=True):
        t0 = time.time(); r = Ref(verbose=False); s.r = r; ctx.prec = 400
        s.b = r.bq; b = s.b; s.a0 = r.a; s.aq = r.D.aq; s.one = one = fmpq(1); s.ab = arb(b)
        s.h, s.w, s.p = r.h, r.w, r.p
        s.Wfull = r.Wfull
        # Y~ on [b,1.2] (exact continuation of ref2's Y~ on [b,1], same code as ref2/ycert.ybuild)
        Y = load_Y(r); RHS, Wr, Wp = rhs_pw(r); a = r.a; X1 = one + b; X2 = fmpq(6, 5)
        A1 = corr(Y.reflect(), r.h, one, X1); Yx1 = add(restrict_to(RHS, one, X1), A1, -1, clip(merge(RHS.P, A1.P), one, X1)).scale(1 / a); Y1 = concat(Y, Yx1)
        A2 = corr(Y1.reflect(), r.h, X1, X2); Yx2 = add(restrict_to(RHS, X1, X2), A2, -1, clip(merge(RHS.P, A2.P), X1, X2)).scale(1 / a); s.Ye = concat(Y1, Yx2)
        s.Yb = s.Ye.at(b); s.wb = s.w.at(b)
        cut = min(q for q in s.Wfull.P if q >= fmpq(13, 10)); s.Wc_ = restrict_to(s.Wfull, b, cut); s.We = even(s.Wc_)      # W even on [-cut,cut]
        lo_, hi_ = fmpq(-3, 20), fmpq(23, 20)                     # [-.15, 1.15] covers every argument used below
        # F on [-b,b] (refaudit make_ref.py):  F(x) = corr(w,h)(x) for 0<=x<b ;  F(-y) = a0 W(y) + corr(h,W)(y) = corr(h,W)(y) for 0<=y<b (W = 0 on (-b,b))
        Fp = corr(s.w, s.h, fmpq(0), b); Fm = corr(s.h, s.Wc_, fmpq(0), b).reflect(); s.F = concat(Fm, Fp)
        s.omF = PW(s.F.P, [1 - q for q in s.F.f])                 # 1 - F on [-b,b) ; 0 on [b, inf) (outside the support)
        # Fh = F - a0 W on [b - .12, 1.15]
        Fl = restrict_to(s.F, b - fmpq(3, 25), b); Wr_ = restrict_to(s.Wfull, b, hi_)
        s.Fh = concat(Fl, PW(Wr_.P, [1 - q * s.a0 for q in Wr_.f]))
        # W*p on [-.15, 1.15], S_h^T Y, S_p^T Y, zeta
        s.Wp = corr(s.We, s.p, lo_, hi_)
        A = corr(s.Ye.reflect(), s.h, b - fmpq(3, 25), hi_); B = corr(s.Ye, s.h, b - fmpq(3, 25), hi_); s.STh = add(A, B)
        A = corr(s.Ye.reflect(), s.p, b - fmpq(3, 25), hi_); B = corr(s.Ye, s.p, b - fmpq(3, 25), hi_); s.SpY = add(A, B)
        Wpr = restrict_to(s.Wp, b - fmpq(3, 25), hi_); s.zeta = sub(Wpr, s.STh, clip(merge(Wpr.P, s.STh.P), b - fmpq(3, 25), hi_))
        # correlations Y*h, Y*p on [-.17,.28]
        s.Yh = corr(s.Ye, s.h, fmpq(-17, 100), fmpq(7, 25)); s.Yp = corr(s.Ye, s.p, fmpq(-17, 100), fmpq(7, 25))
        # tail integrals Hbar, Pbar on [b - .12, 1] (constant below b)
        Hb = tail_int(s.h); Pb = tail_int(s.p)
        s.Hbar = concat(const_pw(Hb.at(b), b - fmpq(3, 25), b), Hb); s.Pbar = concat(const_pw(Pb.at(b), b - fmpq(3, 25), b), Pb)
        # continued functions (jumps removed) for L0_x
        s.W_c = PW(Wr_.P, [q - s.wb for q in Wr_.f]) if False else None
        Wr2 = restrict_to(s.Wfull, b, fmpq(6, 5)); s.W_c = PW(Wr2.P, [q - s.wb for q in Wr2.f])            # on [b,1.2]
        s.Y_c = PW(s.Ye.P, [q - s.Yb for q in s.Ye.f])                                                      # on [b,1.2]
        s.h_c = concat(s.h, const_pw(1 / s.a0, one, fmpq(13, 10))); s.p_c = concat(s.p, const_pw(-1 / s.a0 ** 2, one, fmpq(13, 10)))
        s.one01 = const_pw(1, b, one)
        s.dh = PW(s.h.P, [1 / s.a0 - q for q in s.h.f]); s.dp = PW(s.p.P, [-1 / s.a0 ** 2 - q for q in s.p.f])
        # phi1, phi2 data on [b,1]:  phi1 = (W' E_m + E_p h')/N1 ; phi2 = E_m gm + E_p gp   (E_m = e^{-lam(s-b)/2}/sqrt(l0), E_p = sqrt(l0) e^{lam(s-b)/2})
        s.Wd = restrict_to(s.Wfull, b, one).der(); s.hd = s.h.der()
        # L_b = E_m [W_c(r) - W_c(r-b)] + E_p [h_c(r+b) - h(r)]
        Wcs = shift(restrict_to(s.W_c, b, one - b), b)                     # W_c(r - b) for r in [2b, 1] (0 below 2b)
        Wcb = restrict_to(s.W_c, b, one); s.Lbm = sub(Wcb, Wcs, clip(merge(Wcb.P, Wcs.P), b, one))
        hcs = shift(restrict_to(s.h_c, fmpq(2) * b, one + b), -b)          # h_c(r + b) for r in [b, 1]
        s.Lbp = sub(hcs, s.h, clip(merge(hcs.P, s.h.P), b, one))
        s.l0 = arb(L0Q)
        N1sq = s.wint([(s.Wd, s.Wd, -1), (s.Wd, s.hd, 0, 2), (s.hd, s.hd, 1)], b, one)
        s.N1 = N1sq.sqrt()
        cb = s.wint([(s.Lbm, s.Wd, -1), (s.Lbm, s.hd, 0), (s.Lbp, s.Wd, 0), (s.Lbp, s.hd, 1)], b, one) / s.N1
        Lb2 = s.wint([(s.Lbm, s.Lbm, -1), (s.Lbm, s.Lbp, 0, 2), (s.Lbp, s.Lbp, 1)], b, one)
        s.cb = cb; s.N2 = (Lb2 - cb ** 2).sqrt()
        s.gm = lin([(1 / s.N2, s.Lbm), (-cb / (s.N1 * s.N2), s.Wd)], b, one); s.gp = lin([(1 / s.N2, s.Lbp), (-cb / (s.N1 * s.N2), s.hd)], b, one)
        s.p1m = scaled(s.Wd, 1 / s.N1); s.p1p = scaled(s.hd, 1 / s.N1)
        if verbose: print('RefObjects: %.1f s; N1 %s  <L_b,phi1> %s  N2 %s  F(b-) %s  Y(b+) %s  (radii %.1e %.1e %.1e)' % (time.time() - t0, s.N1.str(15), cb.str(15), s.N2.str(15), s.F.at(b, -1).str(12), s.Yb.str(12), float(s.N1.rad()), float(cb.rad()), float(s.N2.rad())), flush=True)

    def wint(s, terms, lo, hi):
        """sum over terms (F, G, w[, k]) of k * int_lo^hi F G e^{w lam (s-b)} l0^{-w} ds   (w in {-1,0,1}: weights E_m^2, 1, E_p^2)"""
        tot = arb(0)
        for t in terms:
            F, G, w = t[:3]; k = t[3] if len(t) > 3 else 1
            P = clip(merge(F.P, G.P), max(lo, F.P[0], G.P[0]), min(hi, F.P[-1], G.P[-1])); H = mul(F, G, P)
            if w == 0: v = H.integral()
            else: v = int_exp(H, P[0], P[-1], w * LAM, s.b, K=40) * s.l0 ** w
            tot += v * k
        return tot

if __name__ == '__main__':
    R = RefObjects()
    b = R.b
    print('a0', R.a0.str(15), 'b', arb(b).str(15), 'w(b)', R.wb.str(12), "p(b+)", R.p.at(b).str(10), "h'(b+)", R.hd.at(b).str(10))
    print('F(0)', R.F.at(fmpq(0)).str(12), "1-F(b-)", (1 - R.F.at(b, -1)).str(12), ' a0 w(b)', (R.a0 * R.wb).str(12))
    print('zeta(b)', R.zeta.at(b).str(12), ' (-beta0 = -3.85625689)', ' Fh(b-)', R.Fh.at(b, -1).str(10), 'Fh(b+)', R.Fh.at(b).str(10))
    print('pieces: F %d Fh %d Wp %d zeta %d SpY %d Yh %d Ye %d We %d' % (len(R.F.f), len(R.Fh.f), len(R.Wp.f), len(R.zeta.f), len(R.SpY.f), len(R.Yh.f), len(R.Ye.f), len(R.We.f)))
