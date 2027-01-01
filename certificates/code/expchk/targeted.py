# Erdos Problem 170, certificate package.  Piece expchk: Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""expchk/targeted.py -- hand-built exact instances for the negative side of Part 2: each one violates ONE hypothesis of a sign step of
budB-01 3.2 / 4.2 / 4.3 (as listed by ineq.hypotheses; the others hold, unless said) and the step fails on it.

Base instance (all hypotheses of ineq.hypotheses true): M = delta_0 (Mv = 1/d at 0: int M = 1, K = K_lam = delta_0 >= 0), k = eta o eta with
eta = (1/2, 1/2) on {0, 1}, W = 1/4 on b <= |y| <= 2 (even, 0 on (-b,b), so KW(0) = 0 and KW nondecreasing on [0,b) for K >= 0), Y = 0,
alpha' = ap (default 0) with a0 := a1 + gamma - ap, h^ = 1/(2 a1) on [b,1] (p = 0), u = h^ + D~ in [0, 1/a1], Lam = (r0 s0^(j-ib))^2 geometric
with the nominal s0 = s0_for(n) >= 1, G and e >= 0, e0 = |e|, e2 = e([2b-2dl, 1]).

KLAM_FILTER: M proportional to (6, 5, -2, 2, -2, 5, 6) on |j| <= 3 (found by an exhaustive search over small integer vectors): K = M*M >= 0 at
every lag (K(+-2) = 0) but K_lam(+-2) < 0 for s0 = 25/24 (n = 50).  It separates the hypothesis K_lam >= 0 from K >= 0.
"""
from pf import PF, Q, Z, ONE, HALF, delta, corr
from model import Inst, grid_params
from ineq import s0_for, R0, geo_lr

KLAM_HALF = [2, -2, 5, 6]            # M(0), M(1), M(2), M(3) (unnormalised)


def klam_filter(d):
    v = [KLAM_HALF[abs(j)] for j in range(-3, 4)]
    tot = sum(v)
    return PF(-3, [Q(x, tot) / d for x in v])


def build(n, Mv=None, G=None, e=None, u=None, hv=None, pv=None, ap=Z, s0=None, lr=None, Y=None, k=None, Dtv=None, a1=Q(5, 8)):
    ib, nc, ndel = grid_params(n)
    d = Q(1, n)
    s0 = s0_for(n) if s0 is None else s0
    G = PF(1, [d / 4] * (ib - 1)) if G is None else G
    gam = G.total()
    a0 = a1 + gam - ap                                     # alpha' = a1 + gamma - a0 = ap
    hv = PF(ib, [ONE / (2 * a1)] * (n - ib + 1)) if hv is None else hv
    pv = PF(ib, [Z] * (n - ib + 1)) if pv is None else pv
    hhv = hv + pv * ap
    if Dtv is None:
        u = PF(ib, [Z] * (n - ib + 1)) if u is None else u
        Dtv = (u - hhv).restrict(ib, n)
    W = PF(-2 * n, [Q(1, 4) if abs(kk) >= ib else Z for kk in range(-2 * n, 2 * n + 1)]).trim()
    Y = PF(ib, [Z]) if Y is None else Y
    Mv = PF(0, [ONE / d]) if Mv is None else Mv
    if k is None:
        eta = PF(0, [HALF, HALF]); k = corr(eta, eta)
    e = PF(ib, [d / 4] * (n - ib + 1)) if e is None else e
    lr = geo_lr(ib, ib - ndel - 3, n + ndel + 3, s0) if lr is None else lr
    m = a0 + (hv * d).total()
    I = Inst(n, ib, nc, ndel, a0, a1, ap, G, e, Dtv, hv, pv, W, Y, [(ONE, Mv)], k, lr, m, s0=s0)
    e0 = e.total()
    e2 = sum((e.at(t) for t in range(2 * ib - 2 * ndel, n + 1)), Z)
    return I, e0, e2


def atoms(pairs):
    """finite measure from {point: mass}"""
    out = PF(0, [])
    for x, mass in pairs.items():
        out = out + delta(x, mass)
    return out


def ones_except(lo, hi, val, zeros=(), only=None):
    """values val on [lo, hi] except 0 at the points of `zeros` (or val only at the points of `only`)"""
    vals = []
    for r in range(lo, hi + 1):
        if only is not None:
            vals.append(val if r in only else Z)
        else:
            vals.append(Z if r in zeros else val)
    return PF(lo, vals)


def cases():
    """list of (key prefix of the step, hypothesis dropped, description, builder)"""
    C = []
    n = 50; ib, nc, ndel = grid_params(n); d = Q(1, n); a1 = Q(5, 8)
    zero_h = PF(ib, [Z] * (n - ib + 1))

    # ---- K_lam >= 0 (with K >= 0 kept), filter KLAM_FILTER, h^ = 0, alpha' = 0  =>  Phi_- = 0, the bounds are 0 or -c_1 int Phi_+
    def g15():
        return build(n, Mv=klam_filter(d), hv=zero_h, u=ones_except(ib, n, ONE / a1, only=(ib,)),
                     G=atoms({1: d, ib - 1: d}))
    C.append(('G15', 'K_lam>=0', 'G = atoms at 1, b-1 (lag b-2); u = 1/a1 only at b, so g(b-2) = Lam K_lam(-2) D~(b) d < 0; bound 0', g15))

    def ge_g():
        return build(n, Mv=klam_filter(d), hv=zero_h, u=ones_except(ib, n, ONE / a1, only=(ib + 2,)),
                     G=atoms({1: d}), e=atoms({ib + 1: d}))
    C.append(('G-e g', 'K_lam>=0', 'G = atom at 1, e = atom at b+1, u = 1/a1 only at b+2: g(b) = Lam K_lam(-2) D~(b+2) d < 0; bound 0', ge_g))

    def j1():
        return build(n, Mv=klam_filter(d), hv=zero_h, u=ones_except(ib, n, ONE / a1, zeros=(n - 2,)))
    C.append(('J1 x=1', 'K_lam>=0', 'u = 1/a1 except u(1-2d) = 0: Phi_+(1) - MLf(1) = Lam K_lam(2) d/a1 < 0', j1))

    def s13():
        return build(n, Mv=klam_filter(d), hv=zero_h, u=ones_except(ib, n, ONE / a1, only=(ib,)), k=PF(0, [ONE]))
    C.append(('S13 x=%d' % (ib - 2), 'K_lam>=0', 'k = delta_0, u = 1/a1 only at b: MLf(b-2) = Lam K_lam(-2) D~(b) d < 0 = -Phi_-', s13))

    def eeg_klam():
        return build(n, Mv=klam_filter(d), hv=zero_h, u=ones_except(ib, n, ONE / a1, only=(2 * ib,)), e=atoms({ib: d, 3 * ib - 2: d}))
    C.append(('e-e g', 'K_lam>=0', 'e = atoms at b, 3b-2d (lag 2b-2d), u = 1/a1 only at 2b: g(2b-2d) = Lam K_lam(-2) D~(2b) d < 0; bound 0', eeg_klam))

    # ---- e-e g: e2, D~ >= -h^, g = 0 on (-inf, 0]
    def eeg_e2():
        I, e0, e2 = build(n, hv=ones_except(ib, n, ONE, only=(2 * ib,)), u=zero_h,
                          e=atoms({ib: 2 * d, 3 * ib: d}))
        return I, e0, e2 / 2
    C.append(('e-e g', 'e2>=e([2b-2dl,1])', 'h^ = 1 only at 2b, u = 0: g(2b) = -Phi_-(2b) = -sup Phi_-; e = 2d at b + d at 3b; e2 := e([2b-2dl,1])/2', eeg_e2))

    def eeg_u():
        return build(n, hv=zero_h, u=ones_except(ib, n, -ONE / a1, only=(2 * ib,)), e=atoms({ib: d, 3 * ib: d}))
    C.append(('e-e g', 'D~>=-h^ (u>=0)', 'h^ = 0, u = -1/a1 at 2b: g(2b) = Lam(2b) D~(2b) < 0; bound 0', eeg_u))

    def eeg_g0():
        return build(n, hv=zero_h, ap=Q(1, 10), Y=PF(-2 * ib, [-ONE]), e=atoms({ib: d, 3 * ib: d}))
    C.append(('e-e g', 'g=0 on (-inf,0]', 'alpha\' = 1/10, Y = -1 at -2b (two-sided), D~ = 0: g(-2b) = -1/10; bound 0', eeg_g0))

    # ---- Lam nondecreasing: geometric with s0 = 24/25 < 1, F alternating with constant |F| on [b,1]
    s0dec = ONE / s0_for(n)

    def alt_dec(G=None, e=None):
        Dt = PF(ib, [(1 if s % 2 == 0 else -1) * s0dec ** (n - s) / (2 * a1) for s in range(ib, n + 1)])
        return build(n, s0=s0dec, Dtv=Dt, G=G, e=e)
    C.append(('c_f: int c_f dG', 'Lam nondecreasing (s0>=1)', 'Lam geometric decreasing (s0 = 24/25), F = sqrt(Lam) f~ = +-A alternating on [b,1], G = atom at 1: c_f(1) = -(25/24)(42/43)|F|^2',
              lambda: alt_dec(G=atoms({1: d}))))
    C.append(('cubic', 'Lam nondecreasing (s0>=1)', 'same F, e = atom at t = b+d (< 2b-2dl, no refl allowance): c_f(b+d) = -(25/24)^9 (34/43)|F|^2 < -s0^-b |F|^2',
              lambda: alt_dec(e=atoms({ib + 1: d}))))

    # ---- Lam geometric: two-point f~ at b, b+d with Lam(b) = rho^2 Lam(b+d)
    def two_point(rho, G=None, e=None):
        lr = geo_lr(ib, ib - ndel - 3, n + ndel + 3, s0_for(n))
        vals = list(lr.c); vals[ib - lr.o + 1] = vals[ib - lr.o] / rho
        lr2 = PF(lr.o, vals, ONE, ONE)
        Dt = PF(ib, [ONE / (2 * rho * a1), -ONE / (2 * a1)])
        return build(n, lr=lr2, Dtv=Dt, G=G, e=e)
    C.append(('c_f: int c_f dG', 'Lam geometric on I', 'Lam(b) = 9 Lam(b+d), f~ = (1/(6a1), -1/(2a1)) at (b, b+d) (balanced F), G = atom at 1: c_f(1) = -(3/2)|F|^2',
              lambda: two_point(3, G=atoms({1: d}))))
    C.append(('|refl(t)|<=ch|F|^2 t=%d' % (2 * ib + 1), 'Lam geometric on I', 'Lam(b) = 100 Lam(b+d), balanced F at (b, b+d): refl(2b+d) = -(10+1/10)/2 |F|^2',
              lambda: two_point(10, e=atoms({2 * ib + 1: d}))))
    C.append(('cubic', 'Lam geometric on I', 'same, e = atom at 2b+d', lambda: two_point(10, e=atoms({2 * ib + 1: d}))))

    # ---- cubic with e0, e2
    def cub_pts(pts, signs, e, e0f=ONE, e2f=ONE):
        s0 = s0_for(n); vals = {}
        for s, sg in zip(pts, signs):
            vals[s] = sg * s0 ** (ib - s) / (2 * a1)            # F(s) = r0 s0^(s-ib) f~(s) = +-r0/(2 a1): balanced
        Dt = PF(ib, [vals.get(s, Z) for s in range(ib, n + 1)])
        I, e0, e2 = build(n, Dtv=Dt, e=e)
        return I, e0 * e0f, e2 * e2f
    C.append(('cubic with e0,e2', 'e2>=e([2b-2dl,1])', 'balanced F = (+A, -A) at (b, 1-b), e = atom at 1: refl(1) = -ch(1-2b)|F|^2; e2 := e(1)/2',
              lambda: cub_pts((ib, n - ib), (1, -1), atoms({n: d}), e2f=HALF)))
    C.append(('cubic with e0,e2', 'e0>=|e|', 'balanced F = (+A, -A, +A) at (b, 2b, 3b), e = atom at b: c_f(b) = -(2/3) s0^-b |F|^2; e0 := |e|/2',
              lambda: cub_pts((ib, 2 * ib, 3 * ib), (1, -1, 1), atoms({ib: d}), e0f=HALF)))

    # ---- refl = 0 below 2b - 2dl needs supp f~ in I, i.e. supp D~ in [b,1]
    def refl_supp():
        return build(n, Dtv=PF(3, [Q(1, 10), Z, Q(1, 10)]))
    C.append(('refl(t)=0 below 2b-2dl t=%d' % ib, 'supp D~ in [b,1]', 'D~ = 1/10 at 3d and 5d (below b): refl(b) = 2 Lam(3d) f~(3d) f~(5d) d != 0', refl_supp))
    return C
