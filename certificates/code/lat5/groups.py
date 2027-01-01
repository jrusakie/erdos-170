# Erdos Problem 170, certificate package.  Piece lat5: Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""lat5/groups.py -- (A) the 13 core groups, transcribed from the table of main-06 section 3; (B) the regrouped core, transcribed from budA-01 (2.1)-(2.4);
(C) the one-variable forms that core's code bounds (budA (3.1), (5.1), (5.3), Prop 5.3, (6.2), 7.1) with the correlation conventions of code/core/onevar.py;
(D) the remaining groups Gmain, GD, Gg, e and E_total (only for the end-to-end check on full instances).
A and B share only the calculus of lat.py and the primitive objects (h, p, W, Y, K, k, D~, u, f_i): every named function of B is rebuilt from budA's text."""
from lat import *


def WIDE(I_):
    """all points where k*phi, k*(h + a0 p), k*p, S_h p, p o p can be nonzero: |x| <= 1 + c"""
    return range(-I_.n - I_.nc - 1, I_.n + I_.nc + 2)


def prim(I_):
    """primitive derived objects common to both sides"""
    if '_der' in I_.__dict__: return I_._der
    o = I(); d = I_.d
    o.hm = Meas({x: v * d for x, v in I_.h.items()}); o.pm = Meas({x: v * d for x, v in I_.p.items()})
    o.hf = as_fn(I_.h); o.pf = as_fn(I_.p)
    o.hhm = o.hm.plus(o.pm, I_.ap)                                            # h^ = h + alpha' p
    o.um = getattr(I_, 'um_override', None) or o.hhm.plus(I_.Dt)              # u = h^ + D~ (= h + D)
    o.Lam = Fn(lambda x: I_.lr(x) ** 2)
    o.comps = []
    K = Meas()
    for eta, M in I_.comps:
        f = mconv(M, I_.Dt)                                                   # f~_i = M_i * D~ (masses)
        F = f.dens(I_.lr)                                                     # F_i = sqrt(Lam) f~_i (masses)
        o.comps.append((eta, M, f, F)); K = K.plus(mconv(M, M), eta)
    o.K = getattr(I_, 'K_override', None) or K
    o.k = I_.k; o.K2 = mconv(I_.k, o.K); o.kk = mconv(I_.k, I_.k)
    # MLf = sum eta_i M_i*(Lam f~_i) as a FUNCTION: masses of M*(Lam f~) divided by d
    ml = Meas()
    for eta, M, f, F in o.comps: ml = ml.plus(mconv(M, f.dens(o.Lam)), eta)
    o.MLf = as_fn({x: v / d for x, v in ml.items()})
    o.intD = I_.Dt.total()
    I_._der = o; return o


# ================================================================================================= (A) the table of main-06 section 3
def core_groups(I_):
    P = prim(I_); a0, a1, ap, b0, ib, d = I_.a0, I_.a1, I_.ap, I_.beta0, I_.ib, I_.d
    W, Y, k, K, K2, kk, hm, pm, hhm, um, Dt = I_.W, I_.Y, P.k, P.K, P.K2, P.kk, P.hm, P.pm, P.hhm, P.um, I_.Dt
    T = {}
    KW = conv(K, W); K2W = conv(k, KW); q = lin((ONE, KW), (-ONE, K2W)); KY = conv(K, Y)
    Fh = conv(hm, W); F = lin((a0, W), (ONE, Fh)); omF = Fn(lambda x: 1 - F(x))
    phi = corr(hm, P.hf); sa, L = I_.sa, I_.L                                  # phi = A[h,h] (values); sigma_a, L (masses)
    pop = corr(pm, P.pf)
    # TW = -(1/2) int q (1_[-1,1] - a0(h+h^-)) - (1/2) int KW sigma_a       (1_[-1,1] dx -> L)
    T['TW'] = -HALF * (pair(q, L) - a0 * (pair(q, hm) + pair(q, hm.refl()))) - HALF * pair(KW, sa)
    # KK = -(1/2) a1^2 <KW, kk>
    T['KK'] = -HALF * a1 ** 2 * pair(KW, kk)
    # P1 = <K2*(1-F), D>,  D = u - h
    Dm = um.plus(hm, -ONE)
    T['P1'] = pair(conv(K2, omF), Dm)
    # b0 = alpha' beta0 <tau, D~>, tau(r) = P(T' > r-b), T' = S + Z
    tau = Fn(lambda r: sum((v * w for s_, v in K.items() for z, w in k.items() if s_ + z > r - ib), Z0))
    T['b0'] = ap * b0 * pair(tau, Dt)
    # psi = alpha' <K*psi, D~>, psi = k*(zeta^ 1_[b,inf)) - zeta^ - beta0 k*(1 - 1_[b,inf)),  zeta^ = W*p - S_h^T Y
    Wp = conv(pm, W)
    zeta = Fn(lambda x: Wp(x) - sum((v * (Y(x - t) + Y(t - x)) for t, v in hm.items()), Z0))      # S_h^T Y = h*(Y + Y^-)
    zc = Fn(lambda x: zeta(x) if x >= ib else Z0); below = Fn(lambda x: Z0 if x >= ib else ONE)
    psi = lin((ONE, conv(k, zc)), (-ONE, zeta), (-b0, conv(k, below)))
    T['psi'] = ap * pair(conv(K, psi), Dt)
    # ell = <ell, f~>, ell = -M*(Fh - k*Fh) + Lam M*(phi - k*phi)      (mixtures: sum eta_i <ell_i, f_i>)
    dFh = lin((ONE, Fh), (-ONE, conv(k, Fh))); dphi = lin((ONE, phi), (-ONE, conv(k, phi)))
    tot = Z0
    for eta, M, f, _ in P.comps:
        A1_, A2_ = conv(M, dFh), conv(M, dphi)
        tot += eta * sum((v * (-A1_(x) + P.Lam(x) * A2_(x)) for x, v in f.items() if v != 0), Z0)
    T['ell'] = tot
    # LS = <MLf, k*sigma_a + a1^2 kk>
    ksa = mconv(k, sa); w_ = ksa.plus(kk, a1 ** 2)
    T['LS'] = pair(P.MLf, w_)
    # A1 = alpha' [K*(1-F)(0) + <q,h> - <K*(Fh - k*Fh), p> + <KY,R0>],  R0 = phi - k*phi + k*sigma_a + a1^2 kk
    KY_R0 = sum((KY(x) * dphi(x) * d for x in WIDE(I_) if KY(x) != 0), Z0) + pair(KY, w_)
    T['A1'] = ap * (conv(K, omF)(0) + pair(q, hm) - pair(conv(K, dFh), pm) + KY_R0)
    # B = alpha'^2 [-(1/2) N_KW(delta0+p, delta0+p) + <q,p> + <KY,rho_p> + alpha' <KY, k*p + A[p,p]>],  rho_p = k*(h + a0 p) + S_h p
    Shp = lin((ONE, corr(hm, P.pf)), (ONE, corr(pm, P.hf)))
    hap = hm.plus(pm, a0)
    rho_p_m = mconv(k, hap)
    rho_p = Fn(lambda x: rho_p_m.get(x, Z0) / d + Shp(x))
    kpp_m = mconv(k, pm); kpp = Fn(lambda x: kpp_m.get(x, Z0) / d + pop(x))
    NP = D0.plus(pm); NN = sum((v * w * KW(y - x) for x, v in NP.items() for y, w in NP.items()), Z0)
    KYint = lambda g: sum((KY(x) * g(x) * d for x in WIDE(I_) if KY(x) != 0), Z0)
    T['B'] = ap ** 2 * (-HALF * NN + pair(q, pm) + KYint(rho_p) + ap * KYint(kpp))
    # Lrho = alpha' <MLf, rho_p> + alpha'^2 <MLf, k*p + A[p,p]>
    MLint = lambda g: sum((P.MLf(x) * g(x) * d for x in range(ib - 2 * I_.nd - 1, I_.n + 2 * I_.nd + 2)), Z0)
    T['Lrho'] = ap * MLint(rho_p) + ap ** 2 * MLint(kpp)
    # KYD = alpha'^2 <KY, k*D~ + A[p,D~] + A[D~,p]>
    T['KYD'] = ap ** 2 * (pair(KY, mconv(k, Dt)) + pair(KY, mcorr(pm, Dt)) + pair(KY, mcorr(Dt, pm)))
    # Q = sum eta_i { -(1/2)<W*f,f> + a1 <Lam f, k*f> + <Lam f, A[u,f] + A[f,h^]> + alpha' <Y, A[f,f]> }
    Q_ = Z0
    for eta, M, f, _ in P.comps:
        fv = as_fn({x: v / d for x, v in f.items()}); Lf = Fn(lambda x, fv=fv: P.Lam(x) * fv(x))
        Q_ += eta * (-HALF * pair(conv(f, W), f) + a1 * pair(Lf, mconv(k, f)) + pair(Lf, mcorr(um, f)) + pair(Lf, mcorr(f, hhm)) + ap * pair(Y, mcorr(f, f)))
    T['Q'] = Q_
    # J2, core part: (int D~)^2 / 2m
    T['J2c'] = P.intD ** 2 / (2 * I_.m)
    return T


CORE13 = ['TW', 'KK', 'P1', 'b0', 'psi', 'ell', 'LS', 'A1', 'B', 'Lrho', 'KYD', 'Q', 'J2c']


# ================================================================================================= (B) budA-01 (2.1)-(2.4)
def regrouped(I_, ctl=()):
    """the terms of budA (2.4), each built from budA's own definitions.  ctl: names of deliberate alterations (negative controls)."""
    P = prim(I_); a0, a1, ap, b0, ib, d, n = I_.a0, I_.a1, I_.ap, I_.beta0, I_.ib, I_.d, I_.n
    W, Y, k, K, hm, pm, um, Dt = I_.W, I_.Y, P.k, P.K, P.hm, P.pm, P.um, I_.Dt
    lo, hi = ib - 2 * I_.nd - 1, n + 2 * I_.nd + 2                                     # window of K*D~, MLf (all points where they can be nonzero)
    sg = lambda nm: -ONE if nm in ctl else ONE
    R = {}
    KW = conv(K, W); K2W = conv(P.K2, W); q = Fn(lambda x: KW(x) - K2W(x))
    F = Fn(lambda x: a0 * W(x) + sum((v * W(x - t) for t, v in hm.items()), Z0)); Fh = Fn(lambda x: F(x) - a0 * W(x))
    KY = conv(K, Y)
    # ---- (2.1): zeta1 = zeta^ + beta0, Z1 = zeta1 1_[b,inf), psi_A = k*Z1 - Z1, psi_B = -zeta1 1_(0,b)
    zeta1 = Fn(lambda x: b0 + sum((v * W(x - t) for t, v in pm.items()), Z0) - sum((v * (Y(x - t) + Y(t - x)) for t, v in hm.items()), Z0))
    Z1 = Fn(lambda x: zeta1(x) if x >= ib else Z0)
    kZ1 = conv(k, Z1); psiA = Fn(lambda x: kZ1(x) - Z1(x)); psiB = Fn(lambda x: -sg('psiB sign') * zeta1(x) if 0 < x < ib else Z0)
    KpA, KpB = conv(K, psiA), conv(K, psiB)
    R['PSI_A'] = pair(KpA, Dt); R['PSI_B'] = pair(KpB, Dt)
    # ---- (2.2): c_P = K2*(1-F), tau = K*k*1_(-inf,b), Pos = <c_P + alpha' beta0 tau, u>
    cP = conv(P.K2, Fn(lambda x: 1 - F(x))); tau = conv(P.K2, Fn(lambda x: ONE if x < ib else Z0))
    R['Pos'] = pair(cP, um) + ap * b0 * pair(tau, um)
    th, tp = pair(tau, hm), pair(tau, pm)
    # ---- (2.3): X = h + a0 p, X~ = X - X_b 1_[b,inf), chi_k = P(x+Z<b), s~ = S_h p + X_b, omega = -X_b chi_k + s~ 1_(0,b), rho_r = k*X~ - X~
    X = Fn(lambda x: P.hf(x) + a0 * P.pf(x)); Xt = Fn(lambda x: X(x) - (I_.Xb if x >= ib else Z0))
    chi = Fn(lambda x: sum((v for z, v in k.items() if x + z < ib), Z0))
    Shp = Fn(lambda x: d * sum((P.hf(y) * P.pf(y + x) + P.pf(y) * P.hf(y + x) for y in range(ib, n + 1)), Z0))
    omega = Fn(lambda x: -sg('X_b chi sign') * I_.Xb * chi(x) + (sg('s~ sign') * (Shp(x) + I_.Xb) if 0 < x < ib else Z0))
    kXt = conv(k, Xt); rho_r = Fn(lambda x: kXt(x) - Xt(x))
    ML = lambda g: sum((P.MLf(x) * g(x) * d for x in range(lo, hi)), Z0)
    R['<MLf,omega>'] = ML(omega); R['<MLf,rho_r>'] = ML(rho_r)
    # ---- (2.5)/(5.x): A1, B0, B3, LR2, KYD'
    phi = Fn(lambda t: d * sum((P.hf(y) * P.hf(y + t) for y in range(ib, n + 1)), Z0))
    kFh, kphi = conv(k, Fh), conv(k, phi)
    KdFh = conv(K, Fn(lambda x: Fh(x) - kFh(x)))
    w_LS = mconv(k, I_.sa).plus(P.kk, a1 ** 2)                                          # w_LS = k*sigma_a + a1^2 kk
    KYR0 = sum((KY(x) * (phi(x) - kphi(x)) * d for x in WIDE(I_) if KY(x) != 0), Z0) + pair(KY, w_LS)
    omK0 = sum((v * (1 - F(-s_)) for s_, v in K.items()), Z0)                            # K*(1-F)(0)
    R['A1'] = omK0 + pair(q, hm) - pair(KdFh, pm) + KYR0 - sg('beta0<tau,h> sign') * b0 * th
    kX = Fn(lambda x: sum((v * X(x - z) for z, v in k.items()), Z0))
    N = KW(0) + 2 * pair(KW, pm) + pair(KW, mcorr(pm, pm))                                # N_KW(delta0+p, delta0+p), KW even
    if 'W odd ok' in ctl: N = sum((v * w * KW(y - x) for x, v in D0.plus(pm).items() for y, w in D0.plus(pm).items()), Z0)
    R['B0'] = -HALF * N + pair(q, pm) + sum((KY(x) * (kX(x) + Shp(x)) * d for x in WIDE(I_) if KY(x) != 0), Z0) - sg('beta0<tau,p> sign') * b0 * tp
    kpp = Fn(lambda x: sum((v * P.pf(x - z) for z, v in k.items()), Z0) + d * sum((P.pf(y) * P.pf(y + x) for y in range(ib, n + 1)), Z0))
    R['B3'] = sum((KY(x) * kpp(x) * d for x in WIDE(I_) if KY(x) != 0), Z0)
    R['LR2'] = ML(kpp)
    kY = conv(k, Y); SpTY = Fn(lambda x: sum((v * (Y(x - t) + Y(t - x)) for t, v in pm.items()), Z0))      # S_p^T Y(x) = int Y(t)[p(x-t)+p(x+t)] dt
    in3 = Fn(lambda x: kY(x) + SpTY(x))
    R["KYD'"] = sum((eta * sum((v / I_.lr(x) * g(x) for x, v in Fm.items() if v != 0), Z0) for eta, M, f, Fm in P.comps for g in (conv(M, in3),)), Z0)
    # ---- Main = TW - <c_P, h>, KK, LS, ELL (F-paired with weight 1/sqrt(Lam)), Q + J2
    TW = -HALF * sum(((I_.L.get(t, Z0) - a0 * (hm.get(t, Z0) + hm.get(-t, Z0))) * q(t) for t in range(-n - 2 * ib, n + 2 * ib + 1)), Z0) - HALF * pair(KW, I_.sa)
    R['Main'] = TW - pair(cP, hm)
    R['KK'] = -HALF * a1 ** 2 * pair(KW, P.kk)
    R['LS'] = pair(P.MLf, w_LS)
    ell = Z0
    for eta, M, f, Fm in P.comps:
        g1, g2 = conv(M, Fn(lambda x: kFh(x) - Fh(x))), conv(M, Fn(lambda x: kphi(x) - phi(x)))
        ell += eta * sum((v * (g1(x) / I_.lr(x) - I_.lr(x) * g2(x)) for x, v in Fm.items() if v != 0), Z0)
    R['ELL'] = ell
    R['Q+J2'] = q_form(I_)
    R['_th'], R['_tp'] = th, tp
    I_._reg = dict(omega=omega, rho_r=rho_r, kX=kX, Shp=Shp, psiA=psiA, psiB=psiB, cP=cP, tau=tau, kpp=kpp, X=X, zeta1=zeta1, chi=chi, w_LS=w_LS, F=F, Fh=Fh, phi=phi, KY=KY, KW=KW, q=q)
    return R


def q_form(I_):
    """Q + J2(core) of (2.4) as written in the first lines of the proof of budA Prop 7.1: sum eta_i { (1/2m)<v*f,f> [v = 1 - mW] + a1 <Lam f, k*f> + int u c_f
    + <Lam f, A[f,h^]> + alpha' <Y, A[f,f]> },  c_f(r) = int Lam(s) f(s) f(s+r) ds      (uses int M_i = +-1 for the J2 part)"""
    P = prim(I_); tot = Z0; d = I_.d
    for eta, M, f, _ in P.comps:
        it = [(x, v) for x, v in f.items() if v != 0]
        A = Z0
        for x, v in it:
            for y, w in it:
                A += v * w * (HALF / I_.m * (1 - I_.m * I_.W(x - y)) + P.Lam(x) / d * (I_.a1 * P.k.get(x - y, Z0) + P.um.get(y - x, Z0) + P.hhm.get(x + y, Z0)) + I_.ap * I_.Y(y - x))
        tot += eta * A
    return tot


def assemble(I_, R):
    """the right side of budA (2.4)"""
    ap = I_.ap
    return (R['Main'] + R['KK'] + R['LS'] + R['ELL'] + R['Q+J2'] + (R['Pos'] + ap * R['<MLf,omega>']) + ap * (R['A1'] + R['PSI_B']) + ap * R['PSI_A']
            + ap * R['<MLf,rho_r>'] + ap ** 2 * R['B0'] + ap ** 3 * R['B3'] + ap ** 2 * (R['LR2'] + R["KYD'"]))


def coeff(I_):
    """multiplicity table of (2.4): coefficient of every regrouped term"""
    ap = I_.ap
    return {'Main': ONE, 'KK': ONE, 'LS': ONE, 'ELL': ONE, 'Q+J2': ONE, 'Pos': ONE, '<MLf,omega>': ap, 'A1': ap, 'PSI_B': ap, 'PSI_A': ap, '<MLf,rho_r>': ap,
            'B0': ap ** 2, 'B3': ap ** 3, 'LR2': ap ** 2, "KYD'": ap ** 2}


def group_map(I_, T, R):
    """group by group: (group of the table) - (its image in (2.4)); budA's table after (2.4).  th = <tau,h>, tp = <tau,p>"""
    ap, b0 = I_.ap, I_.beta0; th, tp = R['_th'], R['_tp']; reg = I_._reg; P = prim(I_)
    cPh, cPu, tu = pair(reg['cP'], P.hm), pair(reg['cP'], P.um), pair(reg['tau'], P.um)
    return {
        'TW': T['TW'] - (R['Main'] + cPh), 'KK': T['KK'] - R['KK'], 'P1': T['P1'] - (cPu - cPh),
        'b0': T['b0'] - (ap * b0 * tu - ap * b0 * th - ap ** 2 * b0 * tp), 'P1+b0 (2.2)': T['P1'] + T['b0'] - (R['Pos'] - cPh - ap * b0 * th - ap ** 2 * b0 * tp),
        'psi': T['psi'] - ap * (R['PSI_A'] + R['PSI_B']), 'ell': T['ell'] - R['ELL'], 'LS': T['LS'] - R['LS'],
        'A1': T['A1'] - ap * (R['A1'] + b0 * th), 'B': T['B'] - (ap ** 2 * (R['B0'] + b0 * tp) + ap ** 3 * R['B3']),
        'Lrho': T['Lrho'] - (ap * R['<MLf,omega>'] + ap * R['<MLf,rho_r>'] + ap ** 2 * R['LR2']), 'KYD': T['KYD'] - ap ** 2 * R["KYD'"],
        'Q+J2': T['Q'] + T['J2c'] - R['Q+J2']}


def pointwise(I_):
    """(2.1) psi = psi_A + psi_B and (2.3) rho_p = omega + rho_r at every point x = 1 .. 1 + 2 delta + 1 (x > 0); max |defect|"""
    P = prim(I_); reg = I_._reg; k = P.k; ib = I_.ib; b0 = I_.beta0
    zeta = lambda x: reg['zeta1'](x) - b0
    r1 = r2 = Z0
    for x in range(1, I_.n + 2 * I_.nd + 2):
        psi = sum((v * (zeta(x - z) if x - z >= ib else Z0) for z, v in k.items()), Z0) - zeta(x) - b0 * sum((v for z, v in k.items() if x - z < ib), Z0)
        r1 = max(r1, abs(psi - reg['psiA'](x) - reg['psiB'](x)))
        r2 = max(r2, abs(reg['kX'](x) + reg['Shp'](x) - reg['omega'](x) - reg['rho_r'](x)))
    return r1, r2


def f_paired(I_, R):
    """the F-paired forms bounded by N_A, N_r, N_2 (budA 6.2(a), 6.4): sum eta_i <M_i*psi_A/sqrt(Lam), F_i> etc."""
    P = prim(I_); reg = I_._reg
    def fp(g, w):                                                              # sum eta_i <w (M_i*g), F_i>
        t = Z0
        for eta, M, f, Fm in P.comps:
            Mg = conv(M, g); t += eta * sum((v * w(x) * Mg(x) for x, v in Fm.items() if v != 0), Z0)
        return t
    inv = lambda x: 1 / I_.lr(x)
    return {'PSI_A': R['PSI_A'] - fp(reg['psiA'], inv), 'rho_r': R['<MLf,rho_r>'] - fp(reg['rho_r'], I_.lr), 'LR2': R['LR2'] - fp(reg['kpp'], I_.lr)}


# ================================================================================================= (C) the one-variable forms, code conventions
def one_variable(I_):
    """core's onevar.py l.25-35 and l.81-83, ref2/q1cert.py build(): functions as corr(f,g)(t) = int f(x) g(x+t) dx, and the expectation forms of budA."""
    P = prim(I_); ib, n, d, a0, a1, b0 = I_.ib, I_.n, I_.d, I_.a0, I_.a1, I_.beta0; W, Y = I_.W, I_.Y; K, k, K2 = P.K, P.k, P.K2; reg = I_._reg
    span = 2 * n + ib
    mW = Meas({x: W(x) * d for x in range(-span + 1, span)})
    phi = reg['phi']; X = reg['X']; Shp = reg['Shp']
    m_of = lambda f, lo, hi: Meas({x: f(x) * d for x in range(lo, hi + 1)})
    hf, pf = P.hf, P.pf
    Fh = corr(mW, hf)                                                                  # Fh = corr(We, h)
    f = {}
    f['Fp'] = corr(P.pm, Fh); f['Yphi'] = corr(m_of(phi, -n, n), Y)
    f['Ysig'] = corr(Meas({x: v for x, v in I_.sa.items() if x > 0}), Y)               # sig = phi - 1 on (0,b)
    f['Wp'] = corr(mW, pf); f['AXY'] = corr(m_of(X, ib, n), Y); f['Gs'] = corr(m_of(Shp, 0, n), Y)
    pop = corr(P.pm, pf); f['PP'] = corr(m_of(pop, -n, n), W); f['Yp'] = corr(P.pm, Y); f['Ypop'] = corr(m_of(pop, -n, n), Y)
    f['Hc'] = Fn(lambda s: sum((P.hm.get(r, Z0) for r in range(ib, ib + s)), Z0)); f['Pc'] = Fn(lambda s: sum((P.pm.get(r, Z0) for r in range(ib, ib + s)), Z0))
    F = reg['F']; omF = Fn(lambda x: 1 - F(x))
    mWp = Meas({x: v for x, v in mW.items() if x >= ib}); Psi = corr(mWp, phi)
    q_ = Fn(lambda z: (Psi(z) + Psi(-z)) / 2 - Psi(0))
    B1 = Fn(lambda x: sum((W(t) * I_.sa.get(t - x, Z0) for t in range(ib, ib + x)), Z0))
    B2 = Fn(lambda x: sum((omF(ib + s - x) * P.hm.get(ib + s, Z0) for s in range(0, x)), Z0))
    theta = Fn(lambda x: B1(abs(x)) + B2(abs(x))); Q1 = Fn(lambda z: q_(z) - theta(z) / 2)
    E = lambda law, g: pair(g, law); SU = mconv(K, P.kk); pos = lambda g: Fn(lambda s: g(s) if s > 0 else Z0)
    R = {}
    R['Main'] = E(K2, Q1) - E(K, Q1) - HALF * E(K, theta)                                                                            # (3.1)
    R['A1'] = (E(K2, omF) + E(K2, f['Fp']) - E(K, f['Fp']) - E(K2, f['Yphi']) + E(K, f['Yphi']) + E(K2, f['Ysig']) + a1 ** 2 * E(SU, Y)
               - b0 * E(K2, pos(f['Hc'])))                                                                                         # (5.1)
    R['B0'] = -HALF * E(K, f['PP']) - E(K2, f['Wp']) + E(K2, f['AXY']) + E(K, f['Gs']) - b0 * E(K2, pos(f['Pc']))                    # (5.3)
    R['B3'] = E(K2, f['Yp']) + E(K, f['Ypop'])                                                                                      # Prop 5.3
    R['KK'] = -HALF * a1 ** 2 * E(SU, W)                                                                                            # Prop 3.2: E W(S+U)
    # LS, sigma part and kk part in expectation form over r (the integrals bounded in Prop 4.1): <MLf, w> = sum_r D~(r) (M*(Lam M*w))(r)
    I_._ov = dict(f=f, theta=theta, Q1=Q1, omF=omF)
    return R


def eq62(I_):
    """budA (6.2): Pos + alpha'<MLf,omega> = int u [c_P + alpha'(beta0 tau - Om)] + alpha' int h^ Om,  Om(r) = int omega^-(t) Lam((t+r)/2) K_lam(t-r) dt,
    with Lam geometric; also checks the kernel fact 1.3(a): M*(Lam M*.) has kernel Lam((t+r)/2) K_lam(t-r)."""
    if I_.s0 is None: return None
    P = prim(I_); reg = I_._reg; d, ib, n, nd = I_.d, I_.ib, I_.n, I_.nd; s0 = I_.s0; l0 = I_.lr(ib) ** 2; ap = I_.ap
    ch = lambda j: (s0 ** j + s0 ** (-j)) / 2
    Kl = Meas()
    for eta, M, f, F in P.comps:
        for x, v in M.items():
            for y, w in M.items(): Kl[x + y] = Kl.get(x + y, Z0) + eta * v * w * ch(x - y)                    # K_lam(u) = int M(u/2-s)M(u/2+s) cosh(lam s) ds, masses
    ker = lambda t, r: l0 * s0 ** (t + r - 2 * ib) * Kl.get(t - r, Z0)                                       # Lam((t+r)/2) K_lam(t-r) dt
    # kernel fact: MLf(t) d = sum_r ker(t,r) D~(r)
    defect = max(abs(P.MLf(t) * d - sum((ker(t, r) * v for r, v in I_.Dt.items()), Z0)) for t in range(ib - 2 * nd - 1, n + 2 * nd + 2))
    Om = Fn(lambda r: -sum((reg['omega'](t) * ker(t, r) for t in range(r - 2 * nd, r + 2 * nd + 1)), Z0))
    g = Fn(lambda r: reg['cP'](r) + ap * (I_.beta0 * reg['tau'](r) - Om(r)))
    return pair(g, P.um) + ap * pair(Om, P.hhm), defect


def eq71(I_):
    """budA Prop 7.1, the exact part (before any inequality), Lam geometric: Q + J2 = sum eta_i { (1/2m)<v*f,f> + a1 int k(z) cosh(lam z/2)(FoF)(z)
    + (1/2a1)<F,BF> + (1/2a1) int (2 a1 u - 1) c_f + int int cosh(lam(x-y)/2) h^(x+y) F F + (alpha'/2) int int Y(|x-y|)/sqrt(Lam Lam) F F }"""
    if I_.s0 is None: return None
    P = prim(I_); d, ib, n = I_.d, I_.ib, I_.n; s0, a1 = I_.s0, I_.a1; ch = lambda j: (s0 ** j + s0 ** (-j)) / 2; tot = Z0
    for eta, M, f, Fm in P.comps:
        it = [(x, v) for x, v in Fm.items() if v != 0]; FoF = mcorr(Fm, Fm)                                  # masses of F o F
        cf = Fn(lambda r: s0 ** (-r) * FoF.get(r, Z0) / d)
        t = sum((HALF / I_.m * v * w * (1 - I_.m * I_.W(x - y)) for x, v in f.items() for y, w in f.items()), Z0)
        t += a1 * sum((v * ch(z) * FoF.get(z, Z0) for z, v in P.k.items()), Z0) / d
        t += 1 / (2 * a1) * sum((d * cf(r) for r in range(ib, n + 1)), Z0)                                  # (1/2a1)<F,BF>, B = (1/2)e^{-lam|x-y|/2} 1_{b<=|x-y|<=1}
        t += 1 / (2 * a1) * sum((d * (2 * a1 * P.um.get(r, Z0) / d - 1) * cf(r) for r in range(ib, n + 1)), Z0)
        t += sum((v * w * (ch(x - y) * P.hhm.get(x + y, Z0) / d + I_.ap / 2 * I_.Y(abs(x - y)) / (I_.lr(x) * I_.lr(y))) for x, v in it for y, w in it), Z0)
        tot += eta * t
    return tot


# ================================================================================================= (D) the other groups and E_total (full instances)
def rest_groups(I_):
    P = prim(I_); reg = I_._reg; a0, a1, ap, gam, ib, d, m = I_.a0, I_.a1, I_.ap, I_.gam, I_.ib, I_.d, I_.m; al = a1 - a0
    G, e, Dt, hhm, um, pm, k = I_.G, I_.e, I_.Dt, P.hhm, P.um, P.pm, P.k; KW, KY, q = reg['KW'], reg['KY'], reg['q']
    K2W = Fn(lambda x: KW(x) - q(x)); KWp = conv(pm, KW); Fh = reg['Fh']; kFh = conv(k, Fh)
    KdFh = conv(P.K, Fn(lambda x: Fh(x) - kFh(x))); cP = reg['cP']; osc = lambda f, x: f(x) - f(0)
    T = {}
    T['Gmain'] = (sum((v * (osc(cP, x) - osc(KdFh, x) - al * K2W(x) - ap * osc(KWp, x)) for x, v in G.items()), Z0) - gam * pair(q, hhm)
                  - HALF * sum((v * w * KW(y - x) for x, v in G.items() for y, w in G.items()), Z0))
    KWD = conv(Dt, KW); T['GD'] = -pair(KWD, G) + gam * pair(K2W, Dt)
    g = Fn(lambda x: P.MLf(x) + ap * KY(x))
    RG = mcorr(G, hhm).plus(mconv(k, hhm), -gam).plus(mcorr(G, Dt)).plus(mconv(k, G), a1).plus(mcorr(G, G))
    T['Gg'] = pair(g, RG) - gam * ap * pair(KY, mconv(k, Dt))
    KWG = conv(G, KW); KomF = conv(P.K, Fn(lambda x: 1 - reg['F'](x)))
    lin_e = lambda x: KomF(x) + a1 * q(x) - ap * (KW(x) + KWp(x)) - KWG(x) + gam * KW(x) - KWD(x)
    Re = mconv(k, e).scale(a1).plus(mcorr(um, e)).plus(mcorr(e, um)).plus(mcorr(G, e)).plus(mcorr(e, e))
    T['e'] = pair(Fn(lin_e), e) - HALF * sum((v * w * KW(y - x) for x, v in e.items() for y, w in e.items()), Z0) + pair(g, Re)
    J = I_.mu1.total() - m; E = e.total()
    T['J'] = J; T['J2 cross'] = E * P.intD / m; T['J2 ee'] = E ** 2 / (2 * m)
    y = Fn(lambda x: KW(x) - g(x) - g(-x)); sigma = mcorr(I_.mu1, I_.mu1).plus(I_.L, -ONE)
    T['E_total'] = J + J ** 2 / (2 * m) - HALF * pair(conv(k, y), sigma)
    return T
