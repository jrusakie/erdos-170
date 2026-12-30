# Erdos Problem 170, certificate package.  Piece fix3s: Section 9 and Appendix H; verify.py group(s): gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""fix3s/transfer.py -- per-quantity exact-versus-approximant transfer bounds for the small-V certificate (replaces smallv's uniform TR = 1e-15).
Note [fix3s-01], section 3.4.  Output data/fix3s/transfer.json (exact balls via svbase.ser plus readable strings) and stdout.

Inputs (taken from other pieces, PROVED there): refaudit's transfer constants (|a*-a~| <= Ea, |b*-b~| <= Eb, sup|h*-h~| <= Eh, sup|w*-w~| <= Ew,
sup|W*-W~| <= EW on [b,5], first-derivative errors Eh1, Ew1, EW1) and ref2's (Ep, Ep1 for p; EYa, EY1 for Y on [b,1.2]), read from ref2's Ref/ybuild;
ref2 section 1.2 (strip convention): every comparison holds off strips of width <= 4 Eb around the true break points, which are partition points
of the approximants (of the form m + n b, |n| <= 6, so misaligned by <= 6 Eb); inside a strip the exact function is continuous on each side and
moves by <= (strip width) x (sup of its next derivative).  Here every partition point of every approximant (except the fixed points +-1) is
given a strip of width STRIPW = 16 Eb, inside which |F* - F~| <= |jump of F~ there| + DEL1.

Definitions (a := |alpha'| <= 1/100 on the whole box; all bounds are monotone in a):
  sup errors      E_F (off strips), DEL1 = 1e-20 (>= E_F + STRIPW (sup|F'| + 1e3) for every F and F' used in a sup; asserted);
  L1 errors       l1(F) = |window| E_F + STRIPW sum_k (|J_k| + DEL1);
  L2 errors       l2(F) = ( |window| E_F^2 + STRIPW sum_k (|J_k| + DEL1)^2 )^(1/2)      (J_k = jumps of F~ at its partition points in the window);
  correlations    |corr(F*,G*) - corr(F~,G~)| <= l1(F) (sup|G~| + DEL1) + (sup|F~| + DEL1) l1(G).
"""
import sys, json, time
sys.path.insert(0, 'code/fix3s')
from svbase import *

def main():
    t0 = time.time(); S = Base(verbose=False); r, Bd = S.r, S.B; b = S.b; one = Q(1); ab = arb(b)
    res = {}; hum = {}
    def put(k, v): v = arb(v); res[k] = ser(v); hum[k] = v.str(6, radius=False) if v.rad() < abs(v.mid()) * arb('1e-3') else v.str(6)
    Ea, Eb, Eh, Ew, EW = [arb(getattr(r, k)) for k in ('Ea', 'Eb', 'Eh', 'Ew', 'EW')]
    Eh1, Ew1, EW1, Ep, Ep1 = [arb(getattr(r, k)) for k in ('Eh1', 'Ew1', 'EW1', 'Ep', 'Ep1')]
    EY, EY1 = arb(Bd['EYa']), arb(Bd['EY1'])
    assert bool(Eb <= arb(EBQ)), 'EBQ must dominate |b* - b~|'
    DEL1 = arb('1e-20'); STRIPW = 16 * Eb; A = arb('0.01')              # A = upper bound of |alpha'| on the box (|alpha'| <= .0063)
    a0 = arb(S.a); W, Ye, h, p = S.W, S.Ye, S.h, S.p
    # ---------------- sup norms of the approximants (on the ranges used)
    Hm = sup_abs(h); Pm = sup_abs(p); Wm = sup_abs(W, b, Q(12, 10)); Ym = sup_abs(Ye)
    Wd, Yd, hd, pd = sup_abs(W.der(), b, Q(12, 10)), sup_abs(Ye.der()), sup_abs(h.der()), sup_abs(p.der())
    Wdd, Ydd, hdd, pdd = sup2(W, b, Q(12, 10)), sup2(Ye), sup2(h), sup2(p)
    wb, Yb, pb = arb(S.wb), arb(S.Yb), arb(S.pb)
    for k, v in (('sup h', Hm), ('sup|p|', Pm), ('sup W [b,1.2]', Wm), ('sup|Y|', Ym), ("sup|W'|", Wd), ("sup|Y'|", Yd), ("sup|h'|", hd), ("sup|p'|", pd),
                 ("sup|W''|", Wdd), ("sup|Y''|", Ydd), ("sup|h''|", hdd), ("sup|p''|", pdd)): put('approx ' + k, v)
    # DEL1 dominates every sup-transfer (value sups: E + STRIPW (first derivative + 1e3); derivative sups: E1 + STRIPW (second derivative + 1e3))
    worst = max([EW + STRIPW * (Wd + 1000), EY + STRIPW * (Yd + 1000), Eh + STRIPW * (hd + 1000), Ep + STRIPW * (pd + 1000),
                 EW1 + Ew1 + STRIPW * (Wdd + 1000), EY1 + STRIPW * (Ydd + 1000), Eh1 + STRIPW * (hdd + 1000), Ep1 + STRIPW * (pdd + 1000)], key=lambda v: float(U(v)))
    assert bool(worst < DEL1), worst
    put('DEL1 (sup transfer of every window constant)', DEL1); put('max (E + strip) over the sup constants (must be < DEL1)', worst)
    # ---------------- values at b (one-sided) and integrals
    TWB = Ew + 2 * Eb * (Wd + 1)                       # |w*(b*) - w~(b~)|  (w~ constant left of b~, continuous at b~)
    TYB = EY + 16 * Eb * (Yd + 1)                      # |Y*(b*+) - Y~(b~+)|
    TPB = Ep + 16 * Eb * (pd + 1)                      # |p*(b*+) - p~(b~+)|
    TH = Eh + 2 * Eb * (Hm + 1)                        # |H*(x) - H~(x)|, H(x) = int_b^{b+x} h   (also with the window shifted by |s| <= .11)
    TP = Ep + 18 * Eb * (Pm + 1)                       # |P*(x) - P~(x)|, P(x) = int_b^{b+x} p   (strip at the jump of p at b, ends moved by Eb)
    TA = Ea / a0 ** 2 * arb('1.01')                    # |1/a* - 1/a~|
    for k, v in (('T w(b)', TWB), ('T Y(b+)', TYB), ('T p(b+)', TPB), ('T H', TH), ('T P', TP), ('T 1/a', TA)): put(k, v)
    # ---------------- L1 / L2 errors of the base functions on windows
    FIXED = (Q(1), Q(-1))
    def strips(F, lo, hi):
        J = [abs(j) for x, j, k in jumps_kinks(F, lo, hi) if x not in FIXED]
        return sum((j + DEL1 for j in J), arb(0)), sum(((j + DEL1) ** 2 for j in J), arb(0)), len(J)
    def l1(F, E, lo, hi):
        s1, s2_, n = strips(F, lo, hi); return arb(hi - lo) * E + STRIPW * s1
    def l2(F, E, lo, hi):
        s1, s2_, n = strips(F, lo, hi); return (arb(hi - lo) * E * E + STRIPW * s2_).sqrt()
    Ywin = (b - Q(1, 100), Q(119, 100))
    L1 = dict(We=l1(S.We, EW, Q(-12, 10), Q(12, 10)), Y=l1(Ye, EY, *Ywin), h=l1(h, Eh, Q(0), one), p=l1(p, Ep, Q(0), one))
    EWc, EYc, Ehc, Epc = EW + TWB, EY + TYB, Eh + TA, Ep + 2 * TA / a0
    L2 = dict(Wc=l2(S.Wc, EWc, Q(-4, 10), Q(125, 100)), Yc=l2(S.Yc, EYc, Q(-4, 10), Q(119, 100)), hc=l2(S.hc, Ehc, Q(0), Q(129, 100)), pc=l2(S.pc, Epc, Q(0), Q(129, 100)),
              W=l2(W, EW, Q(-4, 10), Q(125, 100)), Y=l2(Ye, EY, Q(-4, 10), Q(119, 100)), h=l2(h, Eh, Q(0), one), p=l2(p, Ep, Q(0), one),
              We=l2(S.We, EW, Q(-125, 100), Q(125, 100)), Yev=l2(S.Yev, EY, Q(-119, 100), Q(119, 100)))
    for k, v in L1.items(): put('l1 error ' + k, v)
    for k, v in L2.items(): put('l2 error ' + k, v)
    # ---------------- correlations (sup norm over the whole argument range used)
    def tc(lF, sF, lG, sG): return lF * (sG + DEL1) + (sF + DEL1) * lG
    T = {}
    T['Fh'] = tc(L1['We'], Wm, L1['h'], Hm)            # corr(We, h);   P5h = corr(h, We) has the same bound
    T['Wp'] = tc(L1['We'], Wm, L1['p'], Pm)            # corr(We, p);   P5p = corr(p, We) likewise
    T['P5h'], T['P5p'] = T['Fh'], T['Wp']
    T['P6h'] = tc(L1['Y'], Ym, L1['h'], Hm)            # corr(Y, h);    corr(Y reflected, h) likewise
    T['P6p'] = tc(L1['Y'], Ym, L1['p'], Pm)            # corr(Y, p)
    T['zeta'] = T['Wp'] + 2 * T['P6h']                 # zeta = W*p - S_h^T Y,  S_h^T Y = corr(Y~refl, h) + corr(Y, h)
    T['SpY'] = 2 * T['P6p']                            # S_p^T Y = corr(Y refl, p) + corr(Y, p)
    for k, v in T.items(): put('T corr ' + k, v)
    # ---------------- pointwise budget quantities (a = |alpha'| <= 1/100)
    supH, supP = arb(b + EBQ) * Hm, arb(b + EBQ) * Pm
    TAn = 2 * T['Fh'] + TWB * supH + (wb + TWB) * TH
    TBn = 2 * T['Wp'] + 2 * T['P6h'] + TWB * supP + (wb + TWB) * TP + TYB * supH + (abs(Yb) + TYB) * TH
    TCn = 2 * T['P6p'] + TYB * supP + (abs(Yb) + TYB) * TP
    Tn0 = TAn + A * TBn + A * A * TCn                                                      # |n*0 - n~0|  (J1_0 is evaluated with balls containing a*, b*)
    Tepsn = 4 * T['Fh'] + 4 * A * T['Wp'] + 4 * (T['P5h'] + A * T['P5p']) + 4 * A * (T['P6h'] + A * T['P6p'])   # delta trick, 2 per expectation
    THhat = TH + A * TP                                                                    # sup|H^*(s) - H~^(s)| for the Jb term (used inside final.py)
    TUb = TWB + A * TYB
    TRn = Tn0 + Tepsn
    TC0 = T['Fh'] + A * T['zeta'] + A * A * T['SpY']
    TRC = 3 * TC0                                                                          # C0 transfer + delta trick (2 per expectation) in eps_C
    for k, v in (('T_A', TAn), ('T_B', TBn), ('T_C', TCn), ('T_n0', Tn0), ('T_eps_n (smooth terms)', Tepsn), ('T_Hhat', THhat), ('T_Ub', TUb),
                 ('TR_n', TRn), ('T_C0', TC0), ('TR_C', TRC)): put(k, v)
    # ---------------- L2 transfers of the couplings
    lam, l0 = arb(LAM), arb(L0); DEL, CUTa = arb(DMAX), arb(CUT)
    def wo(d): return (lam * d / 2).exp() / l0.sqrt()                       # max of Lam^{-1/2} on [b - d, ...] (b-free)
    def wi(d): return (l0 * (lam * (1 + d - ab)).exp()).sqrt() * (1 + arb('1e-30'))   # max of Lam^{1/2} on [..., 1 + d] (b~ vs b*: factor e^{2Eb})
    Ae = arb('1.2') + 2 * (2 * DEL).exp() * arb('3e-3')                    # int|M| e^{lam|u|/2} for the weaker hypothesis list (>= the main one)
    wI = (wo(DEL + arb(EBQ)), wi(DEL)); wI1 = (wo(2 * DEL + arb(EBQ)), wi(2 * DEL)); wI2 = (wo(2 * DEL + CUTa + arb(EBQ)), wi(2 * DEL + CUTa))
    eLc = (lam * CUTa / 2).exp()
    def gapL(w): return 2 * w[0] * (L2['Wc'] + A * L2['Yc']) + 2 * w[1] * (L2['hc'] + A * L2['pc'])
    TL0 = gapL(wI); TLM = (1 + Ae) * gapL(wI1)
    TLD = Ae * (1 + eLc) * (2 * wI2[0] * (L2['W'] + A * L2['Y']) + 2 * wI2[1] * (L2['h'] + A * L2['p']))
    supWc, supYc = sup_abs(S.Wc, b, Q(12, 10)), sup_abs(S.Yc, b, Q(12, 10)); suphc, suppc = sup_abs(S.hc), sup_abs(S.pc)
    supLg = 2 * wI[0] * (supWc + A * supYc) + 2 * wI[1] * (suphc + A * suppc)
    TLs = arb(EBQ).sqrt() * supLg                                          # sliver of I* outside I~ (b* < b~)
    TLw = 3 * Eb * arb('1.2').sqrt() * supLg                               # Lam* versus Lam~ in the weights of L
    TRL = TL0 + TLM + TLD + TLs + TLw
    def excL(w): return w[0] * (L2['We'] + A * L2['Yev']) + 2 * w[1] * (L2['h'] + A * L2['p'])
    TE0 = excL(wI); TEM = (1 + Ae) * excL(wI1)
    supLe = wI[0] * (1 / MSTAR + Wm + A * Ym) + 2 * wI[1] * (Hm + A * Pm)
    TEs = arb(EBQ).sqrt() * supLe; TEw = 3 * Eb * arb('1.2').sqrt() * supLe
    TRE = TE0 + TEM + TEs + TEw
    for k, v in (('Ae used', Ae), ('T_L0 (V=0 gap coupling)', TL0), ('T_LM (M-smoothing, delta trick)', TLM), ('T_LDelta (k-smoothing, delta trick)', TLD),
                 ('T_L sliver', TLs), ('T_L weights', TLw), ('TR_L', TRL), ('T_E0 (V=0 excess coupling)', TE0), ('T_EM (M-smoothing)', TEM),
                 ('T_E sliver', TEs), ('T_E weights', TEw), ('TR_E', TRE)): put(k, v)
    # ---------------- phi1, phi2 (exact versus approximant) and the relative factor on Q*
    f1o, f1i = S.f1; Lo, Li = S.Lb
    wob, wi1 = wo(arb(EBQ)), wi(arb(0))                                     # max weights on [b*, 1] / [b~, 1]
    l2f1 = wob * l2(f1o, Ew1 + EW1, b - Q(1, 100), one) + wi1 * l2(f1i, Eh1, b - Q(1, 100), one)
    ELo = 2 * (EW + TWB) + 2 * Eb * (Wd + 1); ELi = 2 * Eh + Eb * (hd + 1) + TA
    l2Lb = wob * l2(Lo, ELo, b - Q(1, 100), one) + wi1 * l2(Li, ELi, b - Q(1, 100), one)
    hdr = json.load(open(OUT + 'coup_gap_header.json')); N1, LB1, N2 = des(hdr['N1']), des(hdr['Lbphi1']), des(hdr['N2'])
    LbN = (N2 ** 2 + LB1 ** 2).sqrt()
    eps1 = 2 * l2f1 / N1
    eps2 = 2 * (2 * l2Lb + (LbN + abs(LB1)) * eps1) / N2
    def erel(rr, m1, m2):
        rr, m1, m2 = arb(rr), arb(m1), arb(m2); w1 = 1 / (4 * rr) - 1 / (4 * (rr + m1)); w2 = 1 / (4 * rr) - 1 / (4 * (rr + m2))
        return 4 * (rr + m1.max(m2)) * (w1 * eps1 * (2 + eps1) + w2 * eps2 * (2 + eps2)) + arb('1e-30')
    eg, ee = erel(RG, M1G, M2G), erel(RE, M1E, M2E)
    for k, v in (('l2 error f1', l2f1), ('l2 error L_b', l2Lb), ('eps_phi1', eps1), ('eps_phi2', eps2), ('eps_rel gap', eg), ('eps_rel excess', ee)): put(k, v)
    out = dict(res=res, readable=hum, notes=dict(A_alpha=str(A), STRIPW='16 Eb', DEL1='1e-20', Ae='1.2 + 2 e^{.11} 3e-3 (weaker list)'))
    json.dump(out, open(OUT + 'transfer.json', 'w'), indent=1)
    for k, v in hum.items(): print('  %-60s %s' % (k, v))
    print('done %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
