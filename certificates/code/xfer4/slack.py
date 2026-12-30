# Erdos Problem 170, certificate package.  Piece xfer4: Appendix I; verify.py group(s): transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""xfer4/slack.py -- fix3g's slack lemma (fix3g-01 2.5) re-derived term by term, with every constant evaluated in arb,
plus the item (3) extras (F on the left, phi value transfer, genuine third-derivative bounds, fix3s stand-ins).  Note: [xfer4-01], sections 5-6.

ROUTE (note 5.1).  fix3g certifies, for the APPROXIMANT problem (h~, w~, p~, W~ of refaudit, Y~ of ref2, a~, b~), lower bounds nlo <= n~ - SLACK,
Celo <= C_e~ - SLACK and upper bounds sqrt(Qup) >= sqrt(Q*~) + ADD12, using a-priori constants (D2, |Delta|, Lipschitz constants, crude G15 / C_e terms)
that are computed from the approximants, hence valid for the approximant problem.  The EXACT problem differs from it, at the same (x or t, nu, a1,
gamma, delta), by:  value transfers of the reference functionals; the shift a* - a~ in alpha' and in every coefficient; the moving weights Lam, E_m, E_p
(b* in the exponent); the slivers between b~ and b* (x-cells tile [0,b~], t-cells tile [b~,1], I = [b - delta, 1 + delta] moves); the change of
phi1, phi2; the 1/m* in E_t; and the truncations used in the per-delta data (K_lam series, Taylor of e^{-lam u/2} and of Lam), whose bounds fix3g
computes (eps_series, eps_exp, eps_lam) but never uses.  The law part needs only VALUE transfers: |Q^dT_y(z)| <= 2 sup|dT|/z^2 and
2V int z^-2 dnu <= 1 (gapL-01 2.3).  So no exact-problem a-priori constant, and no p'' or Y'' transfer, is needed.  Every number below is an exact arb
upper end.  Inputs: data/xfer4/xfer.json (item 1: transfer constants with exact inputs, genuine sups), fix3g's RefObjects (read-only import: the very
approximants of the certificate), the kernel constants of the DECISIVE run e2run (data/e2run/assembly_<shape>.json, floats rounded UP there).  Output: data/xfer4/slack.json
and stdout (log: data/xfer4/slack.log)."""
import sys, json, time
sys.path.insert(0, 'code/xfer4')
from xfer import *                       # ser, des, l1_tight, OUT + refaudit / ref2 helpers (read-only imports; nothing runs on import)
from wext import residual as wres_
sys.path.insert(0, 'code/e2run/g')
import common as F3                      # fix3g's RefObjects (read-only import)
DATE2 = 'data/e2run/'
CODES = ['code/%s/assemble.py' % z for z in ('e2run/g',)]
SHAPES = ('A', 'B', 'C', 'G43', 'G80c')
CSH = dict(A=fmpq(1327, 100), B=fmpq(16), C=fmpq(21), G43=fmpq(87, 2), G80c=fmpq(80))                 # fix3g filters.SHAPES: delta = c sqrt(V/theta)
THETA, LAMQ, L0Q, CUTQ = fmpq(19, 20), 4, fmpq(11, 200), fmpq(1, 20)
A1LO, A1HI, GMAX, SUMMAX = fmpq(621922, 10 ** 6), fmpq(630288, 10 ** 6), fmpq(4416, 10 ** 6), fmpq(6328125, 10 ** 7)
E0Q, E2Q = fmpq(59053, 10 ** 8), fmpq(24125, 10 ** 8)                                                  # e2: corrected value (>= fix3g's .00024124)
RG, M1G, M2G = fmpq(1, 100), fmpq(1, 2), fmpq(1, 5); RE, M1E, M2E = fmpq(894, 10 ** 5), fmpq(3, 10), fmpq(1, 20)
MSTAR = fmpq(1561017821103299203438135867850355403582, 10 ** 39)                                      # fix3g couplings.MSTAR (1/m in E_t)
SLACK = arb(fmpq(1, 10 ** 12)); ADD12 = arb(1e-12)                                                     # fix3g assemble: subtracted from n, C_e / added to sqrt(Q*)

def fleft(r):
    """refaudit's 'transfer bounds F left' (code/refaudit/table.py lines 90-93; printed there, not stored in table.json), re-evaluated with the
    same formulas and approximants, kept as exact arb upper ends.  F(-y) = a W(y) + int h(u) W(y+u) du, 0 <= y <= 4."""
    D = r.D; R = r.R; a, b, h, w, one = D.a, D.b, D.h, D.w, D.one; zero = arb(0)
    Ae, Be, He, We = R['Aerr'], R['Berr'], R['Herr'], R['Werr']; am = a - Ae
    Hm, Lr, TVh, TE, Wm, W1, H1 = [R[k] for k in ('Hm', 'L', 'TVh', 'TE', 'Wm', 'W1', 'H1')]
    h2 = h.der().der(); w1, w2 = w.der(), w.der().der(); phi = corr(h, h, fmpq(0), one)
    r1 = add(h.scale(a), phi, 1, clip(phi.P + h.P, b, one)); e1p = supnorm(r1.der())
    jmp = lambda F: sum((up(F.f[i + 1](arb(-1)) - F.f[i](arb(1))) for i in range(len(F.f) - 1)), zero); jh, jw = jmp(h), jmp(w); eps2 = R['eps'][1]
    sup = lambda F: (lambda g: U(g[1].max(-g[0])))(rngPW(F, tol=1e-9)[1]); M2 = sup(h2); D1 = sup(w1); D2 = sup(w2)
    E1h = U((He * (2 * TVh + TE) + Ae * Lr + e1p) / am); Ls = Lr + E1h; dE = U(E1h + 2 * Ls * Be); Wp = Wm + We
    X = 5; W = r.W5; Rw = r.Wfull; rw, eW = wres_(D, W, Rw, verbose=False); eW1, eW2 = supnorm(rw.der()), supnorm(rw.der().der())
    W_1, W_2 = W.der(), W.der().der(); jW = jmp(W) + up(W.at(one) - w.at(one, -1))
    _, g = rngPW(W, tol=1e-12); Wx = U(g[1].max(-g[0]).max(Wm)); D1x = U(sup(W_1).max(D1)); D2x = U(sup(W_2).max(D2)); kap = U((H1 + He) / am)
    cc = U((Hm * Be * 2 * Wp + He * Wx + Ae * Wx + eW) / am); DW = We; k = 0
    while k * arb(b) < X - 1: DW = U(DW.max(kap * DW + cc)); k += 1
    EW1 = U((He * Wx + Hm * DW + 2 * Hm * DW + 4 * Be * Wx * Ls + Wx * dE + eW1 + 2 * Wx * (jh + 2 * eps2) + Ae * D1x) / am)
    EW2 = U((Hm * EW1 + He * D1x + Ls * (EW1 + 8 * Be * D1x) + D1x * dE + 2 * (DW + Be * D1x) * Ls + 2 * Wx * (E1h + M2 * Be) + eW2 + 4 * (jw + jW) * Lr + 2 * D1x * (jh + 2 * eps2) + Ae * D2x) / am)
    J1 = U(Wm / am ** 2)
    EL0 = U(Ae * Wx + (a + H1 + He) * DW + He * Wx + 8 * Hm * Be * Wx)
    EL1 = U(Ae * D1x + (a + H1 + He) * EW1 + He * D1x + 8 * Hm * Be * D1x + 2 * (jW + jw) * Hm)
    EL2 = U(Ae * D2x + (a + H1 + He) * EW2 + He * D2x + 8 * Hm * Be * D2x + 2 * (jW + jw) * Ls + 2 * (We / am ** 2 + 4 * Wm * Ae / am ** 3) * Hm + 2 * J1 * (He + Ls * Be) + arb(10) ** -30)
    jj_ = sum((up(W_1.f[i + 1](arb(-1)) - W_1.f[i](arb(1))) for i in range(len(W_1.f) - 1) if W_1.P[i + 1] != 1 + b), zero) + \
          sum((up(w1.f[i + 1](arb(-1)) - w1.f[i](arb(1))) for i in range(len(w1.f) - 1) if w1.P[i + 1] != 1 - b), zero)
    EL2 = U(EL2 + 2 * Hm * jj_)
    return dict(EL0=EL0, EL1=EL1, EL2=EL2, EW=DW, EW1=EW1, EW2=EW2)

def check_slack_lines():
    """the four source lines that subtract SLACK / add ADD12, in the decisive e2run/g"""
    need = ("SLACK = arb(fmpq(1, 10 ** 12))", "nlo = alo(n0 + law - d2t - g15 - SLACK)", "Ce = alo(C - d2t - crude - SLACK)",
            "inc = aup((Lx * arb(x2 - x1) / 2 + Ld * hd + Dl) * f2 + ADD12)", "inc = aup((Lt * arb(t2 - t1) / 2 + Ld * hd) * f2 + ADD12)")
    for c in CODES:
        src = open(c).read()
        for z in need: assert src.count(z) == 1, (c, z)
    print('SLACK / ADD12: the same five source lines found once each in e2run/g/assemble.py')

def main():
    t0 = time.time(); res = {}; hum = {}; check_slack_lines()
    def put(k, v, note=''):
        v = arb(v); res[k] = ser(v); hum[k] = v.str(5, radius=False) + ('   ' + note if note else ''); print('  %-78s %s' % (k, hum[k]), flush=True); return v
    X = json.load(open(OUT + 'xfer.json'))['res']
    S_ = {k: des(v) for k, v in X['summary'].items()}; T_ = {k: [des(z) for z in v] for k, v in X['tight'].items()}
    C_ = {k: [des(z) for z in v] for k, v in X['crude'].items()}; A_ = {k: des(v) for k, v in X['approx'].items()}
    R3 = F3.RefObjects(verbose=False); r = R3.r; R = r.R; a = r.a; bq = r.bq; b = arb(bq); aq = R3.aq; one = fmpq(1)
    print('loaded xfer.json + fix3g RefObjects (%.1f s)' % (time.time() - t0), flush=True)
    # ======================= 0. inputs =======================
    Ea, Eb, Eh, Eh1, Ew = S_['Ea'], S_['Eb'], S_['Eh'], S_['Eh1'], S_['Ew']
    EWm, Ew1, Ep, EYa, EzF, EF, dwb = S_['EWm'], S_['Ew1'], S_['Ep'], S_['EYa'], S_['EzF'], S_['EF'], S_['dwb']
    am, om = S_['am'], S_['om']; SW = U(16 * Eb)
    assert bool(abs(a - aq) < arb(10) ** -60) and bool(abs(R3.a0 - a) < arb(10) ** -60)
    S0h, S1h, S2h = T_['h']; S0p, S1p, S2p = T_['p']; S0W, S1W, S2W = T_['W [b,1.32]']; S0Y, S1Y, S2Y = T_['Y']; zt0, zt1, zt2 = T_['zeta^ (0,1.2]']
    Hm, Lh, Pm, Pd, Y0m, Y1m, W0m, W1m = A_['Hm'], A_['L'], A_['Pm'], A_['Pd'], A_['Y0m'], A_['Y1m'], A_['W0m'], A_['W1m']
    l1p, wb, Yb, pb, eps2 = A_['l1p'], A_['wb'], abs(A_['Yb']), A_['pb'], A_['eps2']
    j0Ws, j0Ys, j0hs, j0ps = A_['j0Ws'], A_['j0Ys'], A_['j0hs'], A_['j0ps']                            # sums of the seam value jumps
    dh1, dp1 = U(abs(R3.h.at(one, -1) - 1 / R3.a0)), U(abs(R3.p.at(one, -1) + 1 / R3.a0 ** 2))         # seams of h_c, p_c at 1
    # consistency with fix3g's objects (the same approximants)
    for nm_, u_, v_ in (('w(b)', wb, R3.wb), ('|Y(b+)|', Yb, abs(R3.Yb)), ('p(b+)', pb, R3.p.at(bq))):
        assert bool(abs(u_ - v_) < arb(10) ** -40), nm_
    print('--- 0. inputs (xfer.json: exact-input transfer constants and genuine sups of the exact functions; fix3g objects)')
    FL = fleft(r)
    for k in ('EW', 'EW1', 'EW2'): assert bool(abs(FL[k] - S_[k]) <= arb(10) ** -12 * S_[k]), k     # same as xfer's re-evaluation (other precision: ~1e-26 rel.)
    EL0 = put('EL0 = |F*-F~| on (-4,0) (refaudit table.py formula, exact inputs; not in table.json)', FL['EL0'])
    put("EL1 = |F*'-F~'| on (-4,0) (same; item 3 only)", FL['EL1']); put("EL2 = |F*''-F~''| on (-4,0) (same; item 3 only)", FL['EL2'])
    l1h = U(l1_tight(R3.h)); H1s = U(l1h + Eh)                                                          # int |h~|, int |h*|
    apm0 = U(abs(arb(A1LO - aq)).max(abs(arb(SUMMAX - aq)))); apm = U(apm0 + Ea)                         # |alpha'| (code: a1 + gamma - a~; exact: - a*)
    dA1 = U(abs(arb(A1HI - aq)).max(abs(arb(aq - A1LO))) + Ea)                                           # |a1 - a0|
    c1m = U(1 / am + (arb(aq - A1LO) + Ea) / am ** 2)                                                   # c_1 = 1/a0 - alpha'/a0^2
    whm = U(arb(GMAX) / am ** 2 + dA1 ** 2 / (am ** 2 * arb(A1LO)))                                     # w = 1/a1 - c_1 = gamma/a0^2 + (a1-a0)^2/(a0^2 a1)
    dw = U(Ea * (2 * arb(GMAX) / am ** 3 + 2 * dA1 / (am ** 2 * arb(A1LO)) + 2 * dA1 ** 2 / (am ** 3 * arb(A1LO))))
    TA, TA2 = U(Ea / am ** 2), U(2 * Ea / am ** 3)                                                      # |1/a*-1/a~|, |1/a*^2-1/a~^2|
    dc1 = U(2 * Ea / am ** 2 + apm * TA2)
    dYb = U(EYa + SW * (S1Y + Y1m)); dpb = U(Ep + SW * (S1p + Pd))                                      # |Y*(b*+)-Y~(b~+)|, |p*(b*+)-p~(b~+)|
    dUb = U(dwb + apm * dYb + Ea * (Yb + dYb)); wbYm = U(wb + apm0 * Yb)                                # coefficient w(b) - alpha' Y(b)
    lam, l0 = arb(LAMQ), arb(L0Q); Lsh = U(5 * Eb); assert bool((lam * Eb).exp() - 1 <= Lsh)            # relative change of Lam, E_m, E_p (b* vs b~)
    Lam1 = U(l0 * (lam * (1 - b + Eb)).exp()); LamN = U(l0 * (lam * (arb(CUTQ) + 2 * Eb)).exp())        # sup Lam on z <= 1, on z <= b + c (+ sliver)
    xmax = U(b + Eb)
    for k, v in (('Ea', Ea), ('Eb', Eb), ('Eh', Eh), ('EWm = max(Ew, EW)', EWm), ('Ep', Ep), ('EYa', EYa), ('EzF', EzF), ('EF', EF), ('dwb = |w*(b*)-w~(b~)|', dwb),
                 ('dYb = |Y*(b*+)-Y~(b~+)|', dYb), ('|alpha\'| max (exact problem)', apm), ('c_1 max', c1m), ('w max', whm), ('|w*-w~| (a* shift)', dw),
                 ('|c_1*-c_1~|', dc1), ('|Delta(w(b)-alpha\' Y(b))|', dUb), ('Lsh (relative change of Lam)', Lsh), ('sup Lam on z<=1', Lam1), ('sup Lam on z<=b+c', LamN)):
        put('in: ' + k, v)
    # strips (width 16 Eb around every b-dependent break; inside them only crude genuine bounds are used) and in-strip bounds
    mu_p, mu_W, mu_Y, mu_F, mu_Fh = U(2 * SW), U(8 * SW), U(5 * SW), U(3 * SW), U(4 * SW)
    B_p, B_W, B_Y = U(S0p + Pm), U(S0W + W0m), U(S0Y + Y0m)
    sF = U(S0W * H1s); B_F = U(2 * (1 + sF)); sFh = U(sF.max(1 + (a + Ea) * S0W)); B_Fh = U(2 * sFh)
    # L1 transfers (whole line, strips included) and sup transfers of the correlation-type functions (valid everywhere: they are continuous)
    dp_l1 = U(om * Ep + mu_p * B_p); dY_l1 = U(arb('1.2') * EYa + mu_Y * B_Y); p1s = U(l1p + dp_l1)
    dWp = U(EWm * p1s + mu_W * B_W * S0p + W0m * dp_l1); dYh = U(EYa * H1s + mu_Y * B_Y * S0h + Y0m * Eh); dYp = U(EYa * p1s + mu_Y * B_Y * S0p + Y0m * dp_l1)
    dSpY = U(2 * dYp); dzeta = U(EzF + 2 * SW * zt1); dHbar = Eh; dPbar = dp_l1
    domF = U(EF.max(EL0)); dFh = U(EF.max(Ea * S0W + (a + Ea) * EWm)); E_dh = U(TA + Eh); E_dp = U(TA2 + Ep + 2 * SW * S1p)
    sWp, sYh, sYp = U(S0W * p1s), U(S0Y * H1s), U(S0Y * p1s); sSpY = U(2 * sYp); somF = U(1 + sF); sdh = U(1 / am + S0h); sdp = U(1 / am ** 2 + S0p)
    shc, spc = U(S0h.max(1 / am)), U(S0p.max(1 / am ** 2))
    for k, v in (('int|p*-p~| (strips incl.)', dp_l1), ('int|Y*-Y~| (strips incl.)', dY_l1), ('sup|Delta W*p|', dWp), ('sup|Delta corr(Y,h)|', dYh),
                 ('sup|Delta corr(Y,p)|', dYp), ('sup|Delta S_p^T Y|', dSpY), ('sup|Delta zeta| (EzF + strips)', dzeta), ('sup|Delta(1-F)| off strips', domF),
                 ('sup|Delta Fh| off strips', dFh)):
        put('in: ' + k, v)
    # ======================= phi1, phi2: L1 transfers (shape independent; section 5.5 of the note) =======================
    print('--- phi1, phi2 (L1 norms of exact - approximant on [b,1])')
    # on [b,1] W = w, and L_b uses W only at r and r - b, both in [b,1]: the sharper refaudit constants Ew, Ew1 of w apply (not those of W on [1,1.32])
    Em_in = U((lam * Eb / 2).exp() / l0.sqrt()); Ep_in = U(l0.sqrt() * (lam * (1 - b + Eb) / 2).exp())
    dg1 = U(om * (Em_in * Ew1 + Ep_in * Eh1) + 3 * SW * (Em_in * (S1W + W1m) + Ep_in * (S1h + Lh)) + Lsh * om * (Em_in * S1W + Ep_in * S1h))
    G1s = U(Em_in * S1W + Ep_in * S1h); N1lo = R3.N1.lower(); dN1 = U(dg1 * 2 * G1s / N1lo); assert bool(dN1 < N1lo / 2)
    dphi1 = U(dg1 / N1lo + om * G1s * dN1 / (N1lo * (N1lo - dN1))); P1s = U(G1s / (N1lo - dN1))
    LBs = U(Em_in * 4 * S0W + Ep_in * 2 * shc)
    offLb = U(Em_in * (2 * (Ew + dwb) + Eb * W1m) + Ep_in * (2 * Eh + TA + Eb * Lh) + Lsh * LBs)
    dLb = U(om * offLb + 4 * SW * 2 * LBs); cbhi = abs(R3.cb).upper(); dcb = U(dLb * P1s + LBs * dphi1)
    dpsi = U(dLb + dcb * om * P1s + cbhi * dphi1); Psis = U(LBs + (cbhi + dcb) * P1s)
    N2lo = R3.N2.lower(); dN2 = U(dpsi * 2 * Psis / N2lo); assert bool(dN2 < N2lo / 2)
    dphi2 = U(dpsi / N2lo + om * Psis * dN2 / (N2lo * (N2lo - dN2)))
    for k, v in (('N1~ (lower end)', N1lo), ('int|g1*-g1~|, g1 = W\'E_m + h\'E_p', dg1), ('|N1*-N1~|', dN1), ('int|phi1*-phi1~|', dphi1), ('<L_b,phi1>~ (upper end of |.|)', cbhi),
                 ('int|L_b*-L_b~|', dLb), ('N2~ (lower end)', N2lo), ('int|psi*-psi~|, psi = L_b - cb phi1', dpsi), ('int|phi2*-phi2~|', dphi2)):
        put('phi: ' + k, v)
    Kc = lambda rr, mm: U(arb(mm) / (2 * arb(rr) * (arb(rr) + arb(mm)).sqrt()))                       # |d sqrt(Q*)/d c_i| <= m_i/(2 r sqrt(r+m_i))
    KcG = (Kc(RG, M1G), Kc(RG, M2G)); KcE = (Kc(RE, M1E), Kc(RE, M2E))
    dinvm = U((R['Merr'] + abs(R['m'] - arb(MSTAR))) / ((R['m'] - R['Merr']) * arb(MSTAR)))           # |1/m* - 1/MSTAR|
    put('in: |1/m* - 1/m (code)|', dinvm)
    # ======================= per shape =======================
    out = {}
    for sh in SHAPES:
        J = json.load(open(DATE2 + 'assembly_%s.json' % sh)); kc = J['kconsts']; tot = J['total']
        assert all(z['dl2'] <= 1.05 * z['dl1'] for z in J['rows']) and tot['V_range'][1] >= max(z['V2'] for z in J['rows'])
        hdm = U(arb(max(z['dl2'] - z['dl1'] for z in J['rows'])) * arb('1.00001'))                       # largest delta-cell
        dlo = arb(tot['dl_range'][0]) * arb('0.99999'); dhi = arb(tot['dl_range'][1]) * arb('1.00001'); V2 = arb(tot['V_range'][1])
        M1, supM, supK, supK1, Md2, Mend = [arb(kc[k]) for k in ('M1', 'supM', 'supK', 'supK1', 'Md2', 'Mend')]
        K1 = U(M1 ** 2); Ksp = U(supK / dlo); K1l1 = U(4 * supK1 / dlo); supMp = U(supM / dlo)
        TVx = U(arb(2).sqrt() * Md2 + 2 * Mend); TVMp = U(TVx / dlo)                                     # TV(M_x) as a measure (jumps at +-1 included)
        beta = U(lam * dhi); Kt1 = U(beta.cosh() * M1 ** 2); Ktsp = U(beta.exp() * supM * M1 / dlo)      # Kt = (e^{-beta.} M) * M: int|Kt|, sup|Kt|
        KtTV = U(beta.exp() * (TVx + beta * M1) * M1 / dlo)                                             # int |Kt'|
        tail = beta ** 20 / arb.fac_ui(20) * beta.cosh() * supM * M1; rem35 = (beta / 2) ** 35 / arb.fac_ui(35) * (beta / 2).exp()
        Kterr1 = U(4 * (beta.exp() * tail + (beta / 2).exp() * rem35 * beta.cosh() * supM * M1))        # int |Kt_true - Kt_code| (series j<=9, Taylor deg 34)
        kr = lam / 40; eps_lam = U(kr ** 31 / arb.fac_ui(31) * kr.exp() * kr.exp())                    # relative error of the Taylor (deg 30) of Lam
        Emax = U((lam * (dhi + Eb) / 2).exp() / l0.sqrt()); Epmax = U(l0.sqrt() * (lam * (1 - b + dhi + Eb) / 2).exp())
        lenI = U(1 - b + Eb + 2 * dhi); sqI = lenI.sqrt(); nEm = U(((lam * (dhi + Eb)).exp() / (lam * l0)).sqrt()); nEp = U((l0 * (lam * (1 - b + dhi + Eb)).exp() / lam).sqrt())
        sqV2 = U((2 * V2).sqrt()); Rk = U(arb('1.05') * (2 * arb(THETA)).sqrt() * supM / arb(CSH[sh]))   # sqrt(2V) sup|M|/delta (V <= V(d_{j+1}), d_{j+1}/d_j <= 1.05)
        g, e, q = {}, {}, {}
        # ---------------- gap: n0 terms ----------------
        dKomF = U(K1 * domF + Ksp * mu_F * B_F); dKW = U(K1 * EWm + Ksp * mu_W * B_W); dKY = U(K1 * EYa + Ksp * mu_Y * B_Y)
        dKWp, dKYh, dKYp = U(K1 * dWp), U(K1 * dYh), U(K1 * dYp)
        dJh = U(2 * K1 * (dHbar + Eb * Hm)); dJp = U(2 * K1 * (dPbar + Eb * Pm))
        dPhi1 = U(xmax * Lam1 * Lsh * Kt1)
        dPhidh = U(xmax * Lam1 * ((1 + Lsh) * Kt1 * E_dh + Lsh * Kt1 * (1 / am + Hm)))
        dPhidp = U(xmax * Lam1 * ((1 + Lsh) * Kt1 * E_dp + Lsh * Kt1 * (1 / am ** 2 + Pm)))
        dPhih = U(LamN * ((1 + Lsh) * Kt1 * Eh + Lsh * Kt1 * Hm))
        dPhip = U(LamN * ((1 + Lsh) * (Kt1 * Ep + Ktsp * mu_p * B_p) + Lsh * Kt1 * Pm))
        names = ('Tg', 'KW', 'KWp', 'P6h', 'P6p', 'KY', 'Jh', 'Jp', 'Phi1', 'Phidh', 'Phidp', 'Phih', 'Phip')
        coef = dict(Tg=arb(1), KW=apm0, KWp=apm0, P6h=apm0, P6p=apm0 ** 2, KY=arb(A1HI) * apm0, Jh=wbYm, Jp=wbYm * apm0, Phi1=c1m * whm, Phidh=c1m, Phidp=c1m * apm0,
                    Phih=arb(A1HI), Phip=arb(A1HI) * apm0)
        dT = dict(Tg=2 * dKomF, KW=dKW, KWp=2 * dKWp, P6h=2 * dKYh, P6p=2 * dKYp, KY=dKY, Jh=dJh, Jp=dJp, Phi1=dPhi1, Phidh=dPhidh, Phidp=dPhidp, Phih=dPhih, Phip=dPhip)
        supT = dict(KW=K1 * S0W, KWp=2 * K1 * sWp, P6h=2 * K1 * sYh, P6p=2 * K1 * sYp, KY=K1 * S0Y, Jh=2 * K1 * H1s, Jp=2 * K1 * p1s, Phi1=xmax * Lam1 * Kt1,
                    Phidh=xmax * Lam1 * Kt1 * sdh, Phidp=xmax * Lam1 * Kt1 * sdp, Phih=LamN * Kt1 * S0h, Phip=LamN * Kt1 * S0p)
        dco = dict(KW=Ea, KWp=Ea, P6h=Ea, P6p=2 * apm * Ea, KY=arb(A1HI) * Ea, Jh=dUb, Jp=dUb * apm + wbYm * Ea, Phi1=dc1 * whm + c1m * dw, Phidh=dc1,
                   Phidp=dc1 * apm + c1m * Ea, Phih=arb(0), Phip=arb(A1HI) * Ea)
        for nm in names: g['n0 value transfer ' + nm] = U(coef[nm] * dT[nm])
        g['n0 coefficient shifts (a* in alpha\', c_1, w; w(b), Y(b))'] = U(sum((dco[nm] * supT[nm] for nm in dco), arb(0)))
        g['G15 (1-Lipschitz in sup norm)'] = U(arb(GMAX) * (dPhih + apm0 * dPhip + apm0 * dKY + Ea * (supT['Phip'] + K1 * S0Y)))
        dPsi5h = U(Eh * K1 * S0W + H1s * dKW); dPsi5p = U(dp_l1 * K1 * S0W + l1p * dKW)
        g['law part (2 sum |coef| sup|dT|, value transfers)'] = U(2 * (arb(A1HI) * dKW + dPsi5h + apm0 * dPsi5p + apm0 * dKYh + apm0 ** 2 * dKYp + arb(A1HI) * apm0 * dKY
                                                                     + arb(A1HI) * (dPhih + apm0 * dPhip)))
        g['law part (alpha\' shift)'] = U(2 * Ea * (p1s * K1 * S0W + K1 * sYh + 2 * apm * K1 * sYp + arb(A1HI) * K1 * S0Y + arb(A1HI) * supT['Phip']))
        trf = U(Kterr1 * (1 + eps_lam) + eps_lam * Kt1)
        trPhi1, trPhidh, trPhidp = U(xmax * Lam1 * trf), U(xmax * Lam1 * trf * (1 / am + Hm)), U(xmax * Lam1 * trf * (1 / am ** 2 + Pm))
        trPhih, trPhip = U(LamN * trf * Hm), U(LamN * trf * Pm)
        g['truncation of K_lam series / Taylor of Lam (unused eps of fix3g), n0 + law'] = U(c1m * whm * trPhi1 + c1m * trPhidh + c1m * apm0 * trPhidp
                                                                                             + 3 * arb(A1HI) * (trPhih + apm0 * trPhip))
        LipN0 = U(K1l1 * somF + apm * K1l1 * (S0W + sWp + sYh) + apm ** 2 * K1l1 * sYp + arb(A1HI) * apm * K1l1 * S0Y + (wbYm + dUb) * K1 * (S0h + apm * S0p)
                  + c1m * Lam1 * Kt1 * (whm + sdh + apm * sdp) + arb(A1HI) * LamN * (lam * Kt1 + KtTV) * (S0h + apm * S0p))
        LipG15 = U(arb(GMAX) * (LamN * (lam * Kt1 + KtTV) * (S0h + apm * S0p) + apm * K1l1 * S0Y))
        LipLaw = U(2 * arb(A1HI) * (K1l1 * S0W + apm * K1l1 * S0Y + LamN * (lam * Kt1 + KtTV) * (S0h + apm * S0p)))
        g['x-sliver (b~,b*]: Lip_x(n*) x Eb'] = U((LipN0 + LipG15 + LipLaw) * Eb)
        gap_n = U(sum(g.values(), arb(0)))
        # ---------------- excess: C_e ----------------
        dKFh = U(K1 * dFh + Ksp * mu_Fh * B_Fh)
        e['C: K*Fh'] = dKFh; e['C: alpha\' K*zeta'] = U(apm0 * K1 * dzeta); e['C: alpha\'^2 K*S_p^T Y'] = U(apm0 ** 2 * K1 * dSpY)
        e['C: alpha\' shift'] = U(Ea * K1 * zt0 + 2 * apm * Ea * K1 * sSpY)
        dPhimC = U(Lam1 * ((1 + Lsh) * Kt1 * Eh + Lsh * Kt1 * Hm) + apm0 * Lam1 * ((1 + Lsh) * (Kt1 * Ep + Ktsp * mu_p * B_p) + Lsh * Kt1 * Pm))
        dBt = U(dPhimC + apm0 * dKY + Ea * (Lam1 * Kt1 * S0p + K1 * S0Y)); LipB = U(Lam1 * (lam * Kt1 + KtTV) * (S0h + apm * S0p) + apm * K1l1 * S0Y); LipKW = U(K1l1 * S0W)
        e['crude: gamma max_(t-b,t) KW (value + window end b*)'] = U(arb(GMAX) * (dKW + LipKW * Eb))
        e['crude: gamma max_(t-b,t) [Phi- - alpha\' KY]_+'] = U(arb(GMAX) * (dBt + LipB * Eb))
        e['crude: (e0/2) max_[0,1] KW'] = U(arb(E0Q) / 2 * dKW)
        e['crude: e2 sup_[b-2delta,1] [Phi- - alpha\' KY]_+'] = U(arb(E2Q) * (dBt + LipB * Eb))
        LipC = U(K1l1 * (sFh + apm * zt0 + apm ** 2 * sSpY) + arb(GMAX) * (LipKW + LipB))
        e['t-sliver [b*,b~): Lip_t(C_e*) x Eb'] = U(LipC * Eb)
        exc_C = U(sum(e.values(), arb(0)))
        # ---------------- sqrt(Q*): gap ----------------
        dU = U(M1 * (EWm + dwb) + supMp * mu_W * 2 * B_W); dH = U(M1 * E_dh); dUY = U(M1 * (EYa + dYb) + supMp * mu_Y * 2 * B_Y); dP = U(M1 * (Ep + TA2) + supMp * mu_p * (B_p + 1 / am ** 2))
        sU, sH, sUY, sP = U(M1 * 2 * S0W), U(M1 * shc), U(M1 * 2 * S0Y), U(M1 * spc)
        dA = U(2 * Emax * dU + 2 * Epmax * dH + Lsh * (2 * Emax * sU + 2 * Epmax * sH)); dB = U(2 * Emax * dUY + 2 * Epmax * dP + Lsh * (2 * Emax * sUY + 2 * Epmax * sP))
        dL0 = U(dA + apm0 * dB + Ea * (2 * Emax * sUY + 2 * Epmax * sP))
        dPo = U(M1 * EWm + supMp * mu_W * B_W + apm0 * (M1 * EYa + supMp * mu_Y * B_Y) + Ea * M1 * S0Y)
        dPi = U(M1 * Eh + apm0 * (M1 * Ep + supMp * mu_p * B_p) + Ea * M1 * S0p)
        LPo = U(sqV2 * M1 * (S1W + apm * S1Y) + Rk * (wb + dwb + apm * (Yb + dYb)))                       # sqrt(2V) Lip(P_o): one jump (at b) within reach
        LPi = U(sqV2 * M1 * (S1h + apm * S1p) + Rk * (eps2 + Eh + apm * (pb + dpb) + 1 / am + apm / am ** 2))   # jumps of h^ at b and 1
        LPib = U(sqV2 * M1 * (S1h + apm * S1p) + Rk * (eps2 + Eh + apm * (pb + dpb)))                     # near s = b - delta: the jump at 1 is out of reach
        Dpt = U(Emax * LPo + Epmax * LPi)                                                               # pointwise |Delta(s)| (k-smoothing part of L)
        dDel = U(2 * (nEm * dPo + nEp * dPi) * (1 + Lsh) + Lsh * sqI * Dpt)
        f2 = 1 / (2 * arb(RG).sqrt()); f2e = 1 / (2 * arb(RE).sqrt())
        q['gap (a) |L*-L~|_2/(2 sqrt r), phi fixed'] = U((sqI * dL0 + dDel) * f2)
        L0s = U(2 * Emax * M1 * (2 * S0W + apm * 2 * S0Y) + 2 * Epmax * M1 * (shc + apm * spc)); Lsup = U(L0s + Dpt)
        q['gap (b) phi1, phi2: sum_i K_i sup|L*| int|Delta phi_i|'] = U((KcG[0] * dphi1 + KcG[1] * dphi2) * Lsup)
        Lleft = U(Emax * supMp * Eb * 4 * (S0W + apm * S0Y) + l0.sqrt() * 2 * M1 * (shc + apm * spc) + Emax * LPo + l0.sqrt() * LPib)
        q['gap (c) moving left end of I: sup_S|L*| sqrt(Eb)/(2 sqrt r)'] = U(Lleft * Eb.sqrt() * f2)
        LipL = U(sqI * TVMp * (Emax * (2 * S0W + apm * 2 * S0Y) + Epmax * (shc + apm * spc)))
        q['gap (d) x-sliver: Lip_x(L0*) Eb/(2 sqrt r)'] = U(LipL * Eb * f2)
        # (e) seams: lip_gap / lip_exc count the main jumps only (p at b; W, Y, p at b and h^ at 1) and take W_c, Y_c, h_c, p_c as continuous; the value
        # jumps J of the approximants at the other partition points add J |M|_2 delta^{-1/2} h_x/2 and J |v M|_2 delta^{-1/2} h_delta (each factor <= 2)
        rd = 1 / dlo.sqrt(); vM2, M2_ = arb(kc['vM2']), arb(kc['M2'])
        Jse = U(2 * (Emax * (j0Ws + apm * j0Ys) + Epmax * (j0hs + eps2 + dh1 + apm * (j0ps + dp1))))
        q['gap (e) value seams of the approximants (ignored by lip_gap)'] = U(Jse * rd * (M2_ * arb('.001') + 2 * vM2 * hdm) * f2)
        Qgap = U(sum((v for k, v in q.items() if k.startswith('gap')), arb(0)))
        # ---------------- sqrt(Q*): excess ----------------
        dMW = U(M1 * EWm + supMp * mu_W * B_W); dMh = U(M1 * Eh); dMY = U(M1 * EYa + supMp * mu_Y * B_Y); dMp = U(M1 * Ep + supMp * mu_p * B_p)
        Etsup = U(Emax * (1 / arb(MSTAR) + dinvm + M1 * S0W + 2 * apm * M1 * S0Y) + 2 * Epmax * M1 * (S0h + apm * S0p))
        dEt = U(Emax * (dinvm + dMW) + 2 * Epmax * dMh + apm0 * (2 * Emax * dMY + 2 * Epmax * dMp) + Ea * (2 * Emax * M1 * S0Y + 2 * Epmax * M1 * S0p) + Lsh * Etsup)
        q['excess (a) |E*_t-E~_t|_2/(2 sqrt r_e)'] = U(sqI * dEt * f2e)
        q['excess (b) phi1, phi2'] = U((KcE[0] * dphi1 + KcE[1] * dphi2) * Etsup)
        Eleft = U(Emax * (1 / arb(MSTAR) + dinvm + M1 * S0W + 2 * apm * M1 * S0Y) + 2 * l0.sqrt() * M1 * (S0h + apm * S0p))
        q['excess (c) moving left end of I: sup_S|E*_t| sqrt(Eb)/(2 sqrt r_e)'] = U(Eleft * Eb.sqrt() * f2e)
        LipE = U(sqI * TVMp * (Emax * (S0W + 2 * apm * S0Y) + 2 * Epmax * (S0h + apm * S0p)))
        q['excess (d) t-sliver: Lip_t(E*) Eb/(2 sqrt r_e)'] = U(LipE * Eb * f2e)
        q['excess (e) value seams of the approximants (ignored by lip_exc)'] = U(2 * Jse * rd * (M2_ * arb('.005') + vM2 * hdm) * f2e)
        Qexc = U(sum((v for k, v in q.items() if k.startswith('excess')), arb(0)))
        aux = dict(K1=K1, supK_phys=Ksp, intKp=K1l1, supM_phys=supMp, TVMx=TVx, intKt=Kt1, supKt=Ktsp, intKtp=KtTV, Kterr1=Kterr1, eps_lam=eps_lam, Emax=Emax, Epmax=Epmax,
                   lenI=lenI, sqrt2V=sqV2, Rk=Rk, Delta_pointwise=Dpt, Lsup=Lsup, Lleft=Lleft, Etsup=Etsup, Eleft=Eleft, Lip_x_n=U(LipN0 + LipG15 + LipLaw), Lip_t_Ce=LipC)
        out[sh] = dict(gap=g, exc=e, Q=q, aux=aux, tot=dict(n=gap_n, Ce=exc_C, sqrtQ_gap=Qgap, sqrtQ_exc=Qexc))
        print('--- shape %s: delta in [%.6f, %.6f], V <= %.4e' % (sh, float(dlo), float(dhi), float(V2)), flush=True)
        for grp in ('gap', 'exc', 'Q', 'aux'):
            for k, v in out[sh][grp].items(): put('%s %s: %s' % (sh, grp, k), v)
        put('%s TOTAL effect on n' % sh, gap_n, 'SLACK/effect = %.3g' % float(SLACK / gap_n)); put('%s TOTAL effect on C_e' % sh, exc_C, 'SLACK/effect = %.3g' % float(SLACK / exc_C))
        put('%s TOTAL effect on sqrt(Q*) gap' % sh, Qgap, 'ADD12/effect = %.3g' % float(ADD12 / Qgap)); put('%s TOTAL effect on sqrt(Q*) excess' % sh, Qexc, 'ADD12/effect = %.3g' % float(ADD12 / Qexc))
    print('--- worst over the five shapes (every x- or t-cell, rectangle, alpha\'-interval, delta-cell and admissible law)')
    W_ = {k: max((out[s]['tot'][k] for s in SHAPES), key=lambda v: float(v)) for k in ('n', 'Ce', 'sqrtQ_gap', 'sqrtQ_exc')}
    put('WORST total effect on n', W_['n'], 'SLACK = 1e-12; margin %.3g' % float(SLACK / W_['n']))
    put('WORST total effect on C_e', W_['Ce'], 'SLACK = 1e-12; margin %.3g' % float(SLACK / W_['Ce']))
    wq = W_['sqrtQ_gap'].max(W_['sqrtQ_exc']); put('WORST total effect on sqrt(Q*)', wq, 'ADD12 = 1e-12 (binary); margin %.3g' % float(ADD12 / wq))
    assert bool(100 * W_['n'] < SLACK) and bool(100 * W_['Ce'] < SLACK) and bool(100 * wq < ADD12)
    # ======================= item (3) extras =======================
    print('--- item (3): constants used but not provided by refaudit / ref2 tables')
    Ephi0 = put('E0phi = |phi*-phi~| on (0,1) <= Eh (sup|h*| + sup|h~|) (core-01 base function phi, j = 0)', U(Eh * (C_['h'][0] + Hm)))
    S0h_, S1h_, S2h_, S3h_ = C_['h']; S0Yc, S1Yc, S2Yc, S3Yc = C_['Y']; S3Wp = C_['Wp'][3]
    JS2h = U(S2h_ + S1h_ / am ** 2); S3STY = U(2 * S0Yc * om * S3h_ + 2 * S0Yc * JS2h + S1h_ * S1Yc + S2Yc / am); S3z = U(S3Wp + S3STY)
    put("crude genuine sup|zeta^'''| (only for pointwise use of zeta'' inside strips)", S3z)
    nxt = dict(h=C_['h'][3], p=C_['p'][3], W=C_['W'][3], Y=C_['Y'][3], zeta=S3z)
    put("16 Eb x max crude genuine third derivative (strip effect for second-derivative comparisons)", U(SW * max(nxt.values(), key=float)))
    put("16 Eb x max tight genuine sup of orders 1-2 (strip effect for value and first-derivative comparisons)", U(SW * max((S1h, S1p, S1W, S1Y, S2h, S2p, S2W, S2Y, zt1, zt2), key=float)))
    for nm_, gs, st in (("sup|h*|", S0h, Hm + 1), ("sup|p*|", S0p, Pm + 1), ("sup|W*'|", S1W, W1m + 1), ("sup|Y*'|", S1Y, Y1m + 1), ("sup|p*'|", S1p, Pd + 1)):
        assert bool(gs <= st), nm_; put('fix3s "+1" stand-in: tight genuine %s <= approximant sup + 1' % nm_, gs, 'stand-in %.6g' % float(st))
    res['shapes'] = {s: {grp: {k: ser(v) for k, v in out[s][grp].items()} for grp in ('gap', 'exc', 'Q', 'aux', 'tot')} for s in SHAPES}
    res['time'] = time.time() - t0
    json.dump(dict(res=res, readable=hum), open(OUT + 'slack.json', 'w'), indent=0)
    print('done %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
