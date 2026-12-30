# Erdos Problem 170, certificate package.  Piece expchk: Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""expchk/ineq.py -- the sign steps of budB-01 3.2 (Jb, J1, S13, c_f, G6, G15) and 4.2-4.3 (G-e, e-e, cubic) in the exact discrete analogue.

Exponential weight: Lam(j) = l0 s0^(2(j - ib)) on I = supp f~ (s0 rational, s0^2 plays e^{lambda d}); then sqrt(Lam) = r0 s0^(j - ib) is rational,
    Lam((t+r)/2) = l0 s0^(t + r - 2 ib)  and  Lam(r + j) = Lam(r) s0^(2j)   (exact).
Discrete Kt and K_lam (filtB / smallv / ident 8 form):
    Kt(u)    := sum_j M(u-j) M(j) d s0^(2j)                       ( = int M(u-x) M(x) e^{lambda x} dx )
    K_lam(u) := sum_j M(u-j) M(j) d (s0^(2j-u) + s0^(u-2j))/2       ( = int M(u/2-s) M(u/2+s) cosh(lambda s) ds )  = s0^(-u) Kt(u),
and Lemma P(i):  M*(Lam (M*D~))(t) = sum_r Lam((t+r)/2) K_lam(t-r) D~(r) d   EXACTLY (checked).  (F1)-type sign: K >= 0, K_lam >= 0.
    Phi_-(y) = sum_r Lam((y+r)/2) K_lam(y-r) h^(r) d,   Phi_+(z) = sum_r Lam((z+r)/2) K_lam(z-r) (1/a1 - h^(r)) 1_[b,1](r) d.
cosh in the cubic bound: ch(m) := (s0^m + s0^-m)/2 ( = cosh(lambda m d/2) ); e^{-lambda t/2} -> s0^(-t).
"""
import random
from pf import PF, Q, Z, ONE, HALF, conv, corr, pair, oscat, delta, step_ge, abs_ge
from model import Inst, grid_params, rnd, rand_k_eta, rand_k_signed, even_fun


def s0_for(n):
    import math
    D = 24 * max(1, n // 25)
    return Q(round(D * math.exp(2.0 / n)), D)         # s0 ~ e^{lambda d/2}, lambda = 4 (13/12 at n=25, 25/24 at n=40,50, 49/48 at n=100)


R0 = Q(15, 64)                                          # sqrt(l0), l0 = 225/4096 = .0549 (continuum .055)


def geo_lr(ib, lo, hi, s0, r0=R0):
    return PF(lo, [r0 * s0 ** (j - ib) for j in range(lo, hi + 1)], ONE, ONE)


def ch(s0, mexp):
    return (s0 ** mexp + s0 ** (-mexp)) / 2


# ---------------------------------------------------------------------- Kt, K_lam, Phi_-, Phi_+
def Kt_fun(I):
    """total Kt (values) = sum eta_i Kt_i"""
    def mk():
        q = I.s0 ** 2; tot = PF(0, [])
        for c in I.comps:
            Mv, Mm = c['Mv'], c['Mm']; nd = max(-Mv.o, Mv.hi - 1)
            vals = []
            for u in range(-2 * nd, 2 * nd + 1):
                vals.append(sum((Mv.at(u - j) * Mm.at(j) * q ** j for j in range(-nd, nd + 1)), Z))
            tot = tot + PF(-2 * nd, vals) * c['eta']
        return tot
    return I.cache('Kt', mk)


def Klam_fun(I):
    """K_lam computed from its cosh definition (independently of Kt)"""
    def mk():
        s0 = I.s0; tot = PF(0, [])
        for c in I.comps:
            Mv, Mm = c['Mv'], c['Mm']; nd = max(-Mv.o, Mv.hi - 1)
            vals = [sum((Mv.at(u - j) * Mm.at(j) * ch(s0, 2 * j - u) for j in range(-nd, nd + 1)), Z) for u in range(-2 * nd, 2 * nd + 1)]
            tot = tot + PF(-2 * nd, vals) * c['eta']
        return tot
    return I.cache('Klam', mk)


def lam_mid(I, t, r):
    return R0 * R0 * I.s0 ** (t + r - 2 * I.ib)


def phi_kernel(I, meas, lo, hi):
    """y -> sum_r Lam((y+r)/2) K_lam(y-r) meas(r), as a finite function on [lo, hi]"""
    Kl = Klam_fun(I)
    vals = []
    for y in range(lo, hi + 1):
        s = Z
        for j, v in enumerate(meas.c):
            if v != 0:
                r_ = meas.o + j
                kl = Kl.at(y - r_)
                if kl != 0:
                    s += lam_mid(I, y, r_) * kl * v
        vals.append(s)
    return PF(lo, vals)


def Phi_minus(I):
    lo = I.ib - 2 * I.ndel - 2; hi = I.n + 2 * I.ndel + 2
    return I.cache('Phim', lambda: phi_kernel(I, I.hhm, lo, hi))


def Phi_plus(I):
    vm = PF(I.ib, [(ONE / I.a1 - I.hhv.at(r)) * I.d for r in range(I.ib, I.n + 1)])
    lo = I.ib - 2 * I.ndel - 2; hi = I.n + 2 * I.ndel + 2
    return I.cache('Phip', lambda: phi_kernel(I, vm, lo, hi))


def lemmaP_checks(I):
    """exact: K_lam = s0^-u Kt;  MLf = sum_r Lam((t+r)/2) K_lam(t-r) D~(r) d;  Phi_- = M*(Lam M*h^)"""
    Kt = Kt_fun(I); Kl = Klam_fun(I)
    r1 = max(abs(Kl.at(u) - I.s0 ** (-u) * Kt.at(u)) for u in range(Kl.o, Kl.hi))
    lo = I.ib - 2 * I.ndel - 2; hi = I.n + 2 * I.ndel + 2
    ML = phi_kernel(I, I.Dtm, lo, hi)
    r2 = max(abs(ML.at(t) - I.gD.at(t)) for t in range(lo - 3, hi + 4))
    Pm = Phi_minus(I)
    direct = PF(0, [])
    for c in I.comps:
        direct = direct + conv(c['Mv'], I.Lam * conv(c['Mm'], I.hhm)) * c['eta']
    r3 = max(abs(Pm.at(t) - direct.at(t)) for t in range(lo - 3, hi + 4))
    return dict(Klam_vs_Kt=r1, MLf_lemmaP=r2, Phim_vs_MLamMh=r3)


# ---------------------------------------------------------------------- hypotheses (each checked exactly)
def hypotheses(I, e0, e2):
    Kt = Kt_fun(I); Kl = Klam_fun(I)
    u = I.um / I.d
    H = {}
    H['K>=0'] = all(v >= 0 for v in I.K.c)
    H['K_lam>=0'] = all(v >= 0 for v in Kl.c)
    H['k>=0'] = all(v >= 0 for v in I.k.c)
    H['G>=0'] = all(v >= 0 for v in I.G.c)
    H['e>=0'] = all(v >= 0 for v in I.e.c)
    H['D~>=-h^ (u>=0)'] = all(u.at(r) >= 0 for r in range(I.ib, I.n + 1))
    H['D~<=1/a1-h^ (u<=1/a1)'] = all(u.at(r) <= ONE / I.a1 for r in range(I.ib, I.n + 1))
    lo, hi = I.Dtm.support() if not I.Dtm.is_zero() else (I.ib, I.n)
    H['supp D~ in [b,1]'] = lo >= I.ib and hi <= I.n
    H['KW nondecreasing on [0,b)'] = all(I.KW.at(x + 1) >= I.KW.at(x) for x in range(0, I.ib - 1))
    H['KW(0)=0'] = I.KW.at(0) == 0
    H['w(b)-al\'Y(b)>0'] = I.wb - I.ap * I.Yb > 0
    H['c_1>0'] = I.c1 > 0
    H['a1>0'] = I.a1 > 0
    H['g=0 on (-inf,0]'] = all(I.g.at(x) == 0 for x in range(min(I.g.o, -1), 1))
    H['Lam geometric on I'] = all(I.lr.at(j + 1) == I.lr.at(j) * I.s0 for j in range(I.ib - I.ndel - 1, I.n + I.ndel + 1))
    H['Lam nondecreasing (s0>=1)'] = I.s0 >= 1
    H['e0>=|e|'] = e0 >= I.e.total()
    H['e2>=e([2b-2dl,1])'] = e2 >= sum((I.e.at(t) for t in range(2 * I.ib - 2 * I.ndel, I.n + 1)), Z)
    H['alpha\'=a1+gam-a0'] = I.ap == I.a1 + I.gam - I.a0
    H['int M_i=1'] = all(c['Mm'].total() == 1 for c in I.comps)
    return H


# ---------------------------------------------------------------------- the inequalities
def runmax(vals):
    out = []; m = None
    for v in vals:
        m = v if m is None else max(m, v)
        out.append(m)
    return out


def checks(I, e0, e2, xs=None, ts=None):
    """returns {name: (lhs, rhs)} ; each must satisfy lhs >= rhs under its hypotheses.
    The constants of the bounds are the NOMINAL ones of budB (lambda = 4): s0n = s0_for(n) (e^{-lambda x/2} -> s0n^-x, cosh -> ch(s0n, .)),
    whatever the actual Lam of the instance (so that dropping 'Lam geometric' or 'Lam nondecreasing' is a real test)."""
    ib, n, ndel, d, a1, ap, gam, G, e, k = I.ib, I.n, I.ndel, I.d, I.a1, I.ap, I.gam, I.G, I.e, I.k
    s0 = s0_for(n)
    xs = xs if xs is not None else list(range(1, ib))
    ts = ts if ts is not None else list(range(ib, n + 1))
    Pm = Phi_minus(I); Pp = Phi_plus(I)
    F2 = I.Fnorm2()
    out = {}
    coef = I.wb - ap * I.Yb
    kgD = conv(k, I.gD); kPm = conv(k, Pm)
    for x in xs:
        out['Jb x=%d' % x] = (coef * I.beta0_int(x, I.Dtm), -coef * I.beta0_int(x, I.hhm))
        out['J1 x=%d' % x] = (-I.c1 * I.int_last(I.gD, x), -I.c1 * I.int_last(Pp, x))
        out['S13 x=%d' % x] = (a1 * kgD.at(x), -a1 * kPm.at(x))
        cf = sum((c['eta'] * I.cf_at(c, x) for c in I.comps), Z)
        out['|c_f(x)|<=s0^-x|F|^2 x=%d' % x] = (s0 ** (-x) * F2 - abs(cf), Z)
    # aggregated c_f
    cfG = sum((sum((c['eta'] * I.cf_at(c, x) for c in I.comps), Z) * G.at(x) for x in range(G.o, G.hi) if G.at(x) != 0), Z)
    out['c_f: int c_f dG >= -gam|F|^2'] = (cfG, -gam * F2)
    # G6
    NGG = pair(conv(G, I.KW), G)
    out['G6'] = (-HALF * NGG, -gam * sum((I.KW.at(y) * G.at(y) for y in range(G.o, G.hi)), Z))
    # G15
    Hm = Pm - I.KY * ap
    hp = [max(Hm.at(z), Z) for z in range(1, ib)]
    cm = runmax(hp)                                             # cm[y-1] = max_{0<z<=y} [Phi_- - al'KY]_+(z)
    out['G15'] = (pair(I.g, corr(G, G)), -gam * sum((cm[y - 1] * G.at(y) for y in range(1, ib)), Z))
    # G-e (4.2)
    def win_max(fun, t):
        return max(fun(u) for u in range(t - ib + 1, t))       # u in (t-b, t)
    KWm = {t: win_max(I.KW.at, t) for t in ts}
    Hpm = {t: win_max(lambda u: max(Hm.at(u), Z), t) for t in ts}
    out['G-e KW'] = (-pair(conv(G, I.KW), e), -gam * sum((KWm[t] * e.at(t) for t in ts), Z))
    out['G-e g'] = (pair(I.g, corr(G, e)), -gam * sum((Hpm[t] * e.at(t) for t in ts), Z))
    # e-e (4.2)
    maxKW = max(I.KW.at(u) for u in range(0, n + 1))
    supH = max(max(Hm.at(u), Z) for u in range(ib - 2 * ndel, n + 1))
    E = e.total()
    out['e-e KW'] = (-HALF * pair(conv(e, I.KW), e), -(e0 / 2) * maxKW * E)
    out['e-e g'] = (pair(I.g, corr(e, e)), -e2 * supH * E)
    # cubic (4.3)
    lo2 = 2 * (ib - ndel)
    cub = Z
    for t in ts:
        rf = sum((c['eta'] * I.refl_at(c, t) for c in I.comps), Z)
        cf = sum((c['eta'] * I.cf_at(c, t) for c in I.comps), Z)
        if t < lo2:
            out['refl(t)=0 below 2b-2dl t=%d' % t] = (-abs(rf), Z)
        else:
            out['|refl(t)|<=ch|F|^2 t=%d' % t] = (ch(s0, t - lo2) * F2 - abs(rf), Z)
        out['|c_f(t)|<=s0^-t|F|^2 t=%d' % t] = (s0 ** (-t) * F2 - abs(cf), Z)
        out['|c_f(t)|<=s0^-b|F|^2 t=%d' % t] = (s0 ** (-ib) * F2 - abs(cf), Z)      # the form used in (4.4): e^{-lambda t/2} <= e^{-lambda b/2}
        cub += (rf + cf) * e.at(t)
    e_hi = sum((e.at(t) for t in range(lo2, n + 1)), Z)
    out['cubic'] = (cub, -(s0 ** (-ib) * E + ch(s0, n - lo2) * e_hi) * F2)
    out['cubic with e0,e2'] = (cub, -(s0 ** (-ib) * e0 + ch(s0, n - lo2) * e2) * F2)
    return out


def aggregated(I, e0, e2):
    """budB (3.4):  Gmain+GD+Gg >= int [n(x) + <L_x,F>] dG - gam |F|^2,   and the excess analogue
    e-group + |e| int D~/m + a1 int (k*y) de >= int [C_e(t) + <E_t,F>] de - (s0^-ib e0 + ch e2) |F|^2."""
    ib, n, ndel, a1, ap, gam, G, e, k = I.ib, I.n, I.ndel, I.a1, I.ap, I.gam, I.G, I.e, I.k
    s0 = s0_for(n); F2 = I.Fnorm2()
    Pm = Phi_minus(I); Pp = Phi_plus(I); Hm = Pm - I.KY * ap
    kPm = conv(k, Pm)
    cm = runmax([max(Hm.at(z), Z) for z in range(1, ib)])
    coef = I.wb - ap * I.Yb
    gl = sum(I.gap_groups(), Z)
    gr = Z; nvals = {}
    for x in range(G.o, G.hi):
        gx = G.at(x)
        if gx == 0:
            continue
        T = I.psi_terms(x)
        nx = (T['oscKomF'] + T['-alKW'] + T['a1q'] + T['T4'] + T['T5'] + T['T6'] + T['T7']
              - coef * I.beta0_int(x, I.hhm) - I.c1 * I.int_last(Pp, x) - a1 * kPm.at(x) - gam * I.KW.at(x) - gam * cm[x - 1])
        nvals[x] = nx
        gr += (nx + T['<L0,F>'] + T['<Delta,F>']) * gx
    gr -= gam * F2
    el, _ = I.lhs41()
    maxKW = max(I.KW.at(u) for u in range(0, n + 1))
    supH = max(max(Hm.at(u), Z) for u in range(ib - 2 * ndel, n + 1))
    er = Z; Cvals = {}
    for t in range(e.o, e.hi):
        et = e.at(t)
        if et == 0:
            continue
        Ce = (I.C_fun().at(t) - gam * max(I.KW.at(u) for u in range(t - ib + 1, t)) - gam * max(max(Hm.at(u), Z) for u in range(t - ib + 1, t))
              - (e0 / 2) * maxKW - e2 * supH)
        Cvals[t] = Ce
        Et = sum((c['eta'] * I.Et_pair(c, t) for c in I.comps), Z)
        er += (Ce + Et) * et
    lo2 = 2 * (ib - ndel)
    er -= (s0 ** (-ib) * e0 + ch(s0, n - lo2) * e2) * F2
    return dict(gap=(gl, gr), exc=(el, er), n=nvals, Ce=Cvals)


# ---------------------------------------------------------------------- instance generator (all hypotheses true unless dropped)
def ineq_instance(n, seed, ncomp=1, Msigned=False, drop=(), scaleG=1, scale_e=1):
    r = random.Random(seed)
    ib, nc, ndel = grid_params(n)
    d = Q(1, n); s0 = s0_for(n)
    if 'Lam_dec' in drop:
        s0 = ONE / s0
    a0 = rnd(r, .6, .65); a1 = rnd(r, .6, .65)
    G = PF(1, [rnd(r, 0, 1) * d * scaleG for _ in range(1, ib)])
    if 'G_signed' in drop:
        G = PF(1, [rnd(r, -1, 1) * d * scaleG for _ in range(1, ib)])
    gam = G.total(); ap = a1 + gam - a0
    hv = PF(ib, [rnd(r, .2, 2) for _ in range(ib, n + 1)])
    pv = PF(ib, [rnd(r, -3, 3) for _ in range(ib, n + 1)])
    hhv = hv + pv * ap
    # W: even, 0 on |k| < ib, nondecreasing on [ib, ib + 2 ndel] (so K >= 0 gives KW nondecreasing on [0,b))
    wv = {}; w = rnd(r, .1, .5)
    for j in range(ib, 2 * n + 1):
        if j < ib + 2 * ndel + 1:
            if 'W_nonmono' in drop and j > ib:
                w = w - rnd(r, .3, 1)
            elif j > ib:
                w = w + rnd(r, 0, .3)
            wv[j] = w
        else:
            wv[j] = rnd(r, 0, 2)
    W = PF(-2 * n, [wv[abs(kk)] if abs(kk) >= ib else Z for kk in range(-2 * n, 2 * n + 1)]).trim()
    kY = round(1.2 * n)
    if 'g_at0' in drop:
        Y = PF(-kY, [rnd(r, -6, 6) for _ in range(-kY, kY + 1)])
    else:
        Y = PF(ib, [rnd(r, -6, 6) for _ in range(ib, kY + 1)])
    if W.at(ib) - ap * Y.at(ib) <= 0 and 'coef_neg' not in drop:
        Y = Y - PF(ib, [Y.at(ib)])
    if 'coef_neg' in drop:
        Y = Y - PF(ib, [Y.at(ib)]) + PF(ib, [(W.at(ib) + 1) / ap])           # w(b) - al' Y(b) = -1
    comps = []
    etas = [rnd(r, .2, 1) for _ in range(ncomp)]; et = sum(etas, Z); etas = [x / et for x in etas]
    for i in range(ncomp):
        nd = max(1, ndel - i)
        signed = Msigned or ('K_neg' in drop) or ('Kt_neg' in drop)
        for _try in range(500):
            half = [rnd(r, -1.5 if signed else 0, 3) for _ in range(nd + 1)]; half[0] += 2
            Mv = PF(-nd, [half[abs(j)] for j in range(-nd, nd + 1)])
            if Mv.total() == 0:
                continue
            Mv = Mv / (Mv.total() * d)
            Mm = Mv * d; K = conv(Mm, Mm)
            Kt = [sum((Mv.at(uu - j) * Mm.at(j) * s0 ** (2 * j) for j in range(-nd, nd + 1)), Z) for uu in range(-2 * nd, 2 * nd + 1)]
            Kpos = all(v >= 0 for v in K.c); Ktpos = all(v >= 0 for v in Kt)
            if 'K_neg' in drop:
                if not Kpos:
                    break
            elif 'Kt_neg' in drop:
                if not Ktpos:
                    break
            elif Kpos and Ktpos:
                break
        else:
            raise RuntimeError('no filter found')
        comps.append((etas[i], Mv))
    k = rand_k_signed(r, nc) if 'k_neg' in drop else rand_k_eta(r, nc)
    uvals = []
    for _ in range(ib, n + 1):
        z = r.random()
        if 'u_neg' in drop:
            uvals.append(-rnd(r, 0, 2) / a1)
        elif 'u_big' in drop:
            uvals.append((ONE + rnd(r, 0, 1)) / a1)
        elif z < .25:
            uvals.append(Z)
        elif z < .5:
            uvals.append(ONE / a1)
        else:
            uvals.append(rnd(r, 0, 1) / a1)
    u = PF(ib, uvals)
    Dtv = u - hhv.restrict(ib, n)
    e = PF(ib, [rnd(r, 0, 1) * d * scale_e for _ in range(ib, n + 1)])
    if 'e_signed' in drop:
        e = PF(ib, [rnd(r, -1, 1) * d * scale_e for _ in range(ib, n + 1)])
    if 'Lam_rand' in drop:
        lr = PF(ib - ndel - 3, [rnd(r, .05, 3) for _ in range(ib - ndel - 3, n + ndel + 4)], ONE, ONE)
    else:
        lr = geo_lr(ib, ib - ndel - 3, n + ndel + 3, s0)
    m = a0 + (hv * d).total()
    c1 = None
    I = Inst(n, ib, nc, ndel, a0, a1, ap, G, e, Dtv, hv, pv, W, Y, comps, k, lr, m, s0=s0, c1=c1)
    if 'c1_neg' in drop:
        I.c1 = -I.c1
    E = e.total() if 'e_signed' not in drop else sum((abs(v) for v in e.c), Z)
    e0 = E; e2 = sum((e.at(t) for t in range(2 * ib - 2 * ndel, n + 1)), Z)
    if 'e0_small' in drop:
        e0 = E / 2
    if 'e2_small' in drop:
        e2 = e2 / 2
    return I, e0, e2
