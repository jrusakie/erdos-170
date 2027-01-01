# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/ycert.py -- O4(a): rigorous enclosure of the response function Y of main-05 7.1 and of zeta^, beta0, zeta1 and the numbers of 7.1.
   a* Y + S_{h*}^T Y = W* + W* conv p*  on [b*,1.2],  Y = 0 elsewhere.
Arithmetic: arb (python-flint) on exact piecewise polynomials; the reference enters through refaudit's certified approximants and transfer
constants (base.py).  Every printed enclosure is a ball that contains the exact value; the proofs of the error formulas are in [ref2-01],
section 2 (the variable names below are those of the note).  Output: data/ref2/ycert.json + stdout (log: data/ref2/ycert.log)."""
import sys, json, time
sys.path.insert(0, 'code/ref2')
from ysolve import *

def load_Y(r):
    J = json.load(open(OUT + 'Ytilde.json')); P = [fmpq(*map(int, q.split('/'))) for q in J['P']]; co = [[fmpq(*map(int, c.split('/'))) for c in cc] for cc in J['coef']]
    assert P == list(r.h.P); return cheb_to_pw(P, co)

def int_exp(F, lo, hi, c, x0, K=40):
    """rigorous enclosure of int_lo^hi F(x) exp(c (x-x0)) dx for a PW polynomial F (lo,hi exact rationals inside the support)"""
    tot = arb(0); c = arb(c)
    for i, q in enumerate(F.f):
        u, v = F.P[i], F.P[i + 1]
        if v <= lo or u >= hi: continue
        zu = arb(-1) if u >= lo else arb((lo - F.c[i]) / F.r[i]); zv = arb(1) if v <= hi else arb((hi - F.c[i]) / F.r[i])
        r_ = arb(F.r[i]); m = arb(F.c[i]); cr = c * r_; T = arb_poly([0]); term = arb(1)
        for k in range(K + 1): T += arb_poly([0] * k + [term]); term = term * cr / (k + 1)
        rem = abs(cr) ** (K + 1) / arb.fac_ui(K + 1) * abs(cr).exp()                    # |e^{crz} - Taylor_K| <= rem on |z|<=1
        G = (q * T).integral(); val = G(zv) - G(zu); sq = cheb_l1(q)
        tot += (val + arb(0, 1) * (rem * sq * (zv - zu)).upper()) * r_ * (c * (m - arb(x0))).exp()
    return tot

def l1_upper(F, lo=None, hi=None):
    t = arb(0)
    for i, q in enumerate(F.f):
        if (lo is not None and F.P[i + 1] <= lo) or (hi is not None and F.P[i] >= hi): continue
        t += cheb_l1(q) * 2 * arb(F.r[i])
    return U(t)

def sup_abs(F, lo=None, hi=None):
    _, g = rngPW(F, lo, hi, tol=1e-12); return U(g[1].max(-g[0]))

def ybuild(r, pr=lambda *z: None):
    """Y~ on [b,1] (ysolve), its exact continuation to [1,1.2], the error bounds of note section 2 (names as there)."""
    t0 = time.time(); a, b, one = r.a, r.bq, r.one; ab = arb(b); X1 = one + b; X2 = fmpq(6, 5); res = {}
    am = L(a - r.Ea)
    # ---------------- Y~ on [b,1], residual, operator norm, error
    RHS, Wr, Wp = rhs_pw(r); Y = load_Y(r); rs = residual_pw(r, Y, RHS); er = supnorm(rs); er1 = supnorm(rs.der()); er2 = supnorm(rs.der().der())
    # continuation to [1,1+b] and [1+b,1.2] (exact formula, zero residual up to rounding)
    A1 = corr(Y.reflect(), r.h, one, X1); Yx1 = add(restrict_to(RHS, one, X1), A1, -1, clip(merge(RHS.P, A1.P), one, X1)).scale(1 / a); Y1 = concat(Y, Yx1)
    A2 = corr(Y1.reflect(), r.h, X1, X2); Yx2 = add(restrict_to(RHS, X1, X2), A2, -1, clip(merge(RHS.P, A2.P), X1, X2)).scale(1 / a); Ye = concat(Y1, Yx2)
    # norms of the approximants
    Ym = sup_abs(Ye); Y1n = l1_upper(Ye); Ym01 = sup_abs(Y); Wm = U(sup_abs(Wr) + r.EW); Wd = sup_abs(Wr.der()); Wdd = sup_abs(Wr.der().der())
    H1 = U(r.h.integral() + r.Eh); EWm = U(r.Ew.max(r.EW)); EW1m = U(r.Ew1.max(r.EW1)); EW2m = U(r.Ew2.max(r.EW2)); P1s = U(r.P1 + r.Ep); Pm, Pd = r.Pm, r.Pd
    wb = r.w.at(b); Eb = r.Eb
    # transfer residual (note 2.2):  R*-R~,  (W*p)*-(W*p)~ and their first two derivatives (off the strips of width <= 2e-32 around the breaks)
    ER0 = U(EWm * P1s + Wm * (r.Ep + 4 * Pm * Eb) + 4 * Wm * Pm * Eb)                     # sup |(W*p)* - (W*p)~|  on [0,1.2]
    ER = U(EWm + ER0)                                                                    # sup |R* - R~|
    nj = 8; JWd = U(2 * (abs(r.w.der().at(b)) + wb / a ** 2) + 1)                       # sum of |jumps of W'| on [-1.2,1.2] at +-b,+-(1-b) (+1 for safety)
    ER1 = U(EW1m * P1s + fmpq(12, 5) * Wd * r.Ep + 2 * Pm * r.Ew + 2 * wb * r.Ep + 40 * Pm * Wd * Eb)                                     # |Delta (W*p)'|
    ER2 = U(EW2m * P1s + fmpq(12, 5) * Wdd * r.Ep + JWd * r.Ep + nj * 2 * r.Ew1 * Pm + 2 * wb * r.Ep1 + 2 * r.Ew * Pd + 400 * Pm * Wdd * Eb)  # |Delta (W*p)''|
    Etr = U(ER + r.Ea * Ym01 + 2 * r.Eh * Y1n + 100 * Eb)
    Kt = U(r.Kt); EY = U(Kt * (er + Etr))
    EYx1 = U((ER + r.Ea * Ym + EY * H1 + r.Eh * Y1n + 100 * Eb) / am); EYx2 = U((ER + r.Ea * Ym + EY.max(EYx1) * H1 + r.Eh * Y1n + 100 * Eb) / am)
    EYa = U(EY.max(EYx1).max(EYx2))
    pr('Y~: pieces %d, sup|residual| on [b,1] <= %.3e (derivatives %.2e, %.2e);  K\'=|A^-T| <= %s ;  transfer residual <= %.2e' % (len(Y.f), float(er), float(er1), float(er2), Kt.str(6), float(Etr)))
    pr('   |Y*-Y~| <= %.3e on [b,1], %.3e on [1,1+b], %.3e on [1+b,1.2]   (time %.1f)' % (float(EY), float(EYx1), float(EYx2), time.time() - t0))
    res['errors'] = dict(residual=float(er), Kt=float(Kt), transfer=float(Etr), EY=float(EY), EYx1=float(EYx1), EYx2=float(EYx2))
    # derivative of Y: a dY' = -r~' - (S^T dY)' + delta' ;  |(S^T f)'| <= 3|f|/a (note 2.4)
    Ed1 = U(ER1 + EW1m + r.Ea * sup_abs(Ye.der(), b, one) + 2 * r.Eh1 * Y1n + r.Ea / am ** 2 * Ym + 1000 * Eb)
    EY1 = U((er1 + 3 * EYa / am + Ed1) / am)
    return dict(RHS=RHS, Wr=Wr, Wp=Wp, Y=Y, Ye=Ye, er=er, er1=er1, er2=er2, Ym=Ym, Y1n=Y1n, Ym01=Ym01, Wm=Wm, Wd=Wd, Wdd=Wdd, H1=H1, EWm=EWm, EW1m=EW1m, EW2m=EW2m,
                P1s=P1s, Pm=Pm, Pd=Pd, wb=wb, ER0=ER0, ER=ER, ER1=ER1, ER2=ER2, Etr=Etr, Kt=Kt, EY=EY, EYx1=EYx1, EYx2=EYx2, EYa=EYa, Ed1=Ed1, EY1=EY1, res=res, am=am)

def run(verbose=True):
    t0 = time.time(); r = Ref(verbose=verbose); a, b, one = r.a, r.bq, r.one; ab = arb(b); X1 = one + b; X2 = fmpq(6, 5); res = {}
    am = L(a - r.Ea)                                                                          # lower bound for a*
    pr = (lambda *z: print(*z, flush=True)) if verbose else (lambda *z: None)
    def put(k, v, note=''):
        res[k] = dict(mid=arb(v).str(15), lo=L(v).str(16, radius=False), hi=U(v).str(16, radius=False), note=note); pr('  %-34s %-34s %s' % (k, arb(v).str(12), note))
    B = ybuild(r, pr); res.update(B['res'])
    RHS, Wr, Wp, Y, Ye, er, er1, er2, Ym, Y1n, Ym01, Wm, Wd, Wdd, H1, EWm, EW1m, EW2m, P1s, Pm, Pd, wb, ER0, ER, ER1, ER2, Etr, Kt, EY, EYx1, EYx2, EYa, Ed1, EY1 = [B[k] for k in
        'RHS Wr Wp Y Ye er er1 er2 Ym Y1n Ym01 Wm Wd Wdd H1 EWm EW1m EW2m P1s Pm Pd wb ER0 ER ER1 ER2 Etr Kt EY EYx1 EYx2 EYa Ed1 EY1'.split()]
    Eb = r.Eb
    # ---------------- zeta^ = W*p - S_h^T Y (x>0);  zeta~F the same formula for the approximants (exact PW on (0,1.2])
    Wfull = r.Wfull; cut = min(q for q in Wfull.P if q >= fmpq(13, 10)); We = even(restrict_to(Wfull, b, cut))
    WpF = corr(We, r.p, fmpq(0), X2)
    Sh = add(corr(Ye.reflect(), r.h, fmpq(0), X2), corr(Ye, r.h, fmpq(0), X2), 1)
    zF = add(WpF, Sh, -1, clip(merge(WpF.P, Sh.P), fmpq(0), X2))
    z1 = add(Ye.scale(a), restrict_to(Wfull, b, X2), -1)                                   # a~Y~ - W~ on [b,1.2]
    Ez0 = U((a + r.Ea) * EYa + r.Ea * Ym + EWm + 100 * Eb)                                  # |zeta* - (a~Y~-W~)| on [b,1.2]
    EzF = U(ER0 + EYa * 2 * H1 + 2 * r.Eh * Y1n + 100 * Eb)                                 # |zeta* - zeta~F| on (0,1.2]
    Ez1 = U(ER1 + 3 * EYa / am + 2 * r.Eh1 * Y1n + r.Ea / am ** 2 * Ym + 1000 * Eb)         # |zeta*' - zeta~F'| off strips
    Ih2 = U(sup_abs(r.h.der().der()) * (1 - ab) + r.Eh2)                                     # int |h''| over [b,1]
    hpb = r.h.der().at(b)
    Ez2 = U(ER2 + EYa * (2 * Ih2 + hpb + r.Eh1) + EY1 / am + 2 * r.Eh2 * Y1n + 2 * r.Eh1 * Ym + 4 * r.Ea * sup_abs(Ye.der()) + 10 ** 4 * Eb)   # |zeta*'' - zeta~F''|
    pr('zeta: |zeta*-(aY~-W~)| <= %.2e on [b,1.2]; |zeta*-zeta~F| <= %.2e on (0,1.2]; derivative errors %.2e, %.2e;  |Y*\'-Y~\'| <= %.2e' % (float(Ez0), float(EzF), float(Ez1), float(Ez2), float(EY1)))
    res['errors'].update(Ez0=float(Ez0), EzF=float(EzF), Ez1=float(Ez1), Ez2=float(Ez2), EY1=float(EY1))
    pr('--- values (balls contain the exact values)')
    E = lambda v, e: v + arb(0, 1) * e
    Yb = Y.at(b); put('Y(b+)', E(Yb, EY + 50 * Eb)); put('Y(1)', E(Y.at(one, -1), EY)); put('Y(1.15)', E(at(Ye, fmpq(23, 20)), EYx1)); put('Y(1.2)', E(Ye.at(X2, -1), EYx2))
    _, g = rngPW(Ye, tol=1e-14); put('max Y on [b,1.2]', E(g[1], EYa)); put('min Y on [b,1.2]', E(g[0], EYa)); put('sup|Y| on [b,1.2]', E(g[1].max(-g[0]), EYa))
    _, g = rngPW(Ye, one, X2, tol=1e-14); put('min Y on [1,1.2]', E(g[0], EYa)); put('max Y on [1,1.2]', E(g[1], EYa))
    from table import zeros as zeros_
    zc = [x for x in zeros_(Y.der(), fmpq(1, 2), fmpq(9, 10))]; put('argmax Y (zero of Y~\')', zc[0], 'location of the max of Y~ only (Y* within 2e-14 in value)')
    zb = zF.at(b); zb1 = z1.at(b); put('zeta^(b) via aY-W', E(zb1, Ez0 + 50 * Eb)); put('zeta^(b) via W*p-S^TY', E(zb, EzF + 50 * Eb))
    beta0 = -(zb1 + arb(0, 1) * (Ez0 + 50 * Eb)); put('beta0 = -zeta^(b)', beta0)
    zp = zF.der().at(b); put("zeta1'(b+) = zeta^'(b+)", E(zp, Ez1 + 10 ** 4 * Eb)); put("Y'(b+)", E((zp + r.w.der().at(b)) / a, (Ez1 + r.Ew1 + 10 ** 4 * Eb) / am))
    zm = zF.der().at(b, -1); put("zeta^'(b-)", E(zm, Ez1 + 10 ** 4 * Eb))
    for nm, lo_, hi_ in (('[b,1.2]', b, X2), ('[b,1]', b, one), ('(0,b)', fmpq(0), b)):
        _, g = rngPW(zF, lo_, hi_, tol=1e-12); put('min zeta^ on ' + nm, E(g[0], EzF)); put('max zeta^ on ' + nm, E(g[1], EzF))
    # zeta1 near b on the left (used by psi): zeta1(b - u) for u = .05, .11, .16
    for u in (fmpq(1, 20), fmpq(11, 100), fmpq(4, 25)):
        put('zeta1(b-%s)' % float(u), E(zF.at(b - u) + beta0, 2 * EzF + 2 * (Ez0 + 50 * Eb)))
    # ---------------- total variation of zeta1' (= int |zeta1''| as a measure)
    pr('--- total variation of zeta1\' (int|zeta\'\'|): smooth part + jumps')
    dz = zF.der(); big = []
    for i in range(1, len(dz.f)):
        j = dz.f[i](arb(-1)) - dz.f[i - 1](arb(1))
        if float(abs(j)) > 1e-8: big.append((dz.P[i], j))
    for x_, j in big: put("jump of zeta' at %.6f" % float(arb(x_)), j, '')
    res['jumps'] = [[float(arb(x_)), float(j)] for x_, j in big]
    for nm, lo_, hi_ in (('(b,1.055)', b, fmpq(211, 200)), ('(b,1.1)', b, fmpq(11, 10)), ('(b,1.2)', b, X2), ('(b-.16,b)', b - fmpq(4, 25), b), ('(0.001,b)', fmpq(1, 1000), b)):
        sm, jm = tv_pw(dz, lo_, hi_); ln = arb(hi_ - lo_); nb = len([1 for x_, _ in big if lo_ < x_ < hi_])
        errv = U(ln * Ez2 + (nb + 50) * (2 * Ez1 + 10 ** 5 * Eb))
        big_in = sum((abs(j) for x_, j in big if lo_ < x_ < hi_), arb(0)); small_j = jm - big_in
        put('int|zeta1\'\'| smooth part on ' + nm, E(sm + small_j, errv), '(spurious approximant jumps < 1e-8 included)'); put('  + |jumps| on ' + nm, E(big_in, (nb + 1) * 2 * Ez1))
        put('  = TV(zeta1\') on ' + nm, E(sm + jm, errv + (nb + 1) * 2 * Ez1))
    # ---------------- weighted norms of main-05 7.1
    pr('--- norms (Lam = l0 exp(4(x-b)))')
    G3 = add(Ye, add(corr(Ye.reflect(), r.p, b, X2), corr(Ye, r.p, b, X2), 1), 1, None)         # Y + S_p^T Y on [b,1.2]
    pp = corr(r.p, r.p, b, one); G2 = add(r.p, pp, 1)                                            # p + p o p on [b,1]
    EG3 = U(EYa * (1 + 2 * P1s) + 2 * Y1n * r.Ep + 100 * Eb); EG2 = U(r.Ep * (1 + 2 * P1s) + 100 * Eb)
    G3m = sup_abs(G3); G2m = sup_abs(G2)
    for l0 in (fmpq(11, 200), fmpq(3, 50)):
        for Xn in (fmpq(211, 200), X2):
            lam = 4
            iY = int_exp(mul(Ye, Ye), b, Xn, -lam, ab) / arb(l0); iY = iY + arb(0, 1) * (EYa * (2 * Ym + EYa) * (Xn - b) / arb(l0)).upper()
            i3 = int_exp(mul(G3, G3), b, Xn, -lam, ab) / arb(l0); i3 = i3 + arb(0, 1) * (EG3 * (2 * G3m + EG3) * (Xn - b) / arb(l0)).upper()
            Xp = min(Xn, one); ip = int_exp(mul(G2, G2), b, Xp, lam, ab) * arb(l0); ip = ip + arb(0, 1) * (EG2 * (2 * G2m + EG2) * (Xp - b) * arb(l0) * arb(lam * (1 - ab)).exp()).upper()
            tag = 'l0=%.3f,[b,%.3f]' % (float(arb(l0)), float(arb(Xn)))
            put('N_Y=|Y/sqrt(Lam)| ' + tag, iY.sqrt()); put('N3=|(Y+S_p^T Y)/sqrt(Lam)| ' + tag, i3.sqrt()); put('Npp=|sqrt(Lam)(p+pop)| ' + tag, ip.sqrt())
    yp = inner(Y, G2) + arb(0, 1) * (EY * l1_upper(G2) + Y1n * EG2 + EY * EG2).upper(); put('<Y,p+pop>', yp)
    pr('--- p and S_h p (section 7.3, 9)')
    Shp = add(corr(r.h, r.p, fmpq(0), one), corr(r.p, r.h, fmpq(0), one), 1)
    ESh = U(2 * (r.Eh * P1s + H1 * r.Ep) + 100 * Eb)
    put('S_h p(b-)', E(Shp.at(b, -1), ESh)); put('S_h p(b+) (= -a p(b+))', E(Shp.at(b), ESh)); put('p(b+)', E(r.p.at(b), r.Ep))
    _, g = rngPW(r.p, tol=1e-12); put('max p on [b,1]', E(g[1], r.Ep)); put('min p on [b,1]', E(g[0], r.Ep)); put('int p', E(r.p.integral(), r.Ep))
    _, g = rngPW(Shp, fmpq(0), b, tol=1e-12); put('min S_h p on (0,b)', E(g[0], ESh)); put('max S_h p on (0,b)', E(g[1], ESh))
    put('int |p| (upper)', arb(l1_upper(r.p)))
    json.dump(res, open(OUT + 'ycert.json', 'w'), indent=1)
    pr('time %.1f' % (time.time() - t0))
    return r, Ye, zF, z1, res, dict(EY=EY, EYx1=EYx1, EYx2=EYx2, EYa=EYa, EY1=EY1, Ez0=Ez0, EzF=EzF, Ez1=Ez1, Ez2=Ez2, Y=Y, Ye=Ye, RHS=RHS)

if __name__ == '__main__':
    run()
