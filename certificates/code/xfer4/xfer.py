# Erdos Problem 170, certificate package.  Piece xfer4: Appendix I; verify.py group(s): transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""xfer4/xfer.py -- rigorous exact-minus-approximant bounds for p'' on [b,1] and Y'' on [b,1.2], the genuine
a-priori sups used inside the strips, and the inputs they need, recomputed without decimal rounding.  Note: [xfer4-01] (sections 2-4).

Arithmetic: arb balls (python-flint, 500 bits) on EXACT piecewise polynomials (refaudit's PW class).  Everything of other pieces is imported
read-only (refaudit: data/certify/wext; ref2: base/ysolve/ycert); nothing of theirs is modified.  Outputs: data/xfer4/xfer.json (exact balls,
mantissa/exponent strings, plus readable strings) and stdout (log: data/xfer4/xfer.log).

Conventions (note section 1): a* in [a~-Ea, a~+Ea], b* in [b~-Eb, b~+Eb]; am := a~-Ea <= a*; om := 1-b~+Eb >= 1-b*.  A b-dependent break point
beta (b, 2b, 1-2b, 1-b, 1+b) gets the strip {x : |x - beta~| <= 8 Eb} (width 16 Eb, it contains beta* and leaves >= 6 Eb on each side).
"Off strips" means outside every strip of the function concerned and away from the b-independent breaks 1, 1.2 (single points).
When a value f(x -+ b) is transferred at a point x whose argument may fall in a strip of f that is NOT among the declared strips of the result (x near 1,
x near 3b), the bound used is E_f + 16 Eb (sup|f*'| + sup|f~'|): both arguments are on the same side of their break, so one walks to the strip edge.
Every bound is an exact arb upper end (U), every lower bound an exact lower end (L)."""
import sys, json, time
sys.path.insert(0, 'code/ref2')
from ycert import *                      # Ref, ybuild, rhs_pw, sup_abs, l1_upper, restrict_to, concat, PW, corr, add, mul, inner, rngPW, supnorm, even ...
from flint import arf
import certify as _cert
from wext import residual as _wres
OUT = 'data/xfer4/'
TABJ = 'data/refaudit/table.json'

def ser(x):
    x = arb(x); mm, me = x.mid().man_exp(); rm, re = x.rad().man_exp()
    return ['%d' % mm, '%d' % me, '%d' % rm, '%d' % re]

def des(v):
    if isinstance(v, str): return arb(v)
    mm, me, rm, re = (int(z) for z in v); return arb(arf((mm, me)), arf((rm, re)))

def jumps(F, d=0):
    """[(x, jump of F^(d) at x)] at every partition point of F (support ends included, F = 0 outside)"""
    G = F
    for _ in range(d): G = G.der()
    out = []
    for i, x in enumerate(G.P):
        vl = G.f[i - 1](arb(1)) if i > 0 else arb(0); vr = G.f[i](arb(-1)) if i < len(G.f) else arb(0)
        out.append((x, vr - vl))
    return out

def jsum(F, d, exclude, lo=None, hi=None):
    """sum of |jumps of F^(d)| over the partition points not in `exclude` (within [lo,hi] if given): an exact upper bound"""
    t = arb(0)
    for x, j in jumps(F, d):
        if x in exclude: continue
        if (lo is not None and x < lo) or (hi is not None and x > hi): continue
        t += abs(j)
    return U(t)

def jat(F, d, x):
    for y, j in jumps(F, d):
        if y == x: return j
    raise KeyError(x)

def sup_ext(F, e):
    """upper bound of sup |F| over every piece continued polynomially by e (exact rational) on both sides"""
    m = arb(0)
    for i, q in enumerate(F.f):
        z = arb(1) + arb(e) / arb(F.r[i]); m = m.max(enclose(q, -z, z).abs_upper())
    return U(m)

def l1_tight(F, lo=None, hi=None):
    """upper bound of int |F| over the pieces of F meeting [lo,hi] (whole pieces): exact |integral| on pieces where F has a certified constant
    sign (refaudit's rng), Chebyshev-l1 bound (ref2's l1_upper) on the others"""
    t = arb(0)
    for i, q in enumerate(F.f):
        if (lo is not None and F.P[i + 1] <= lo) or (hi is not None and F.P[i] >= hi): continue
        mn, mx = rng(q, 1e-12)
        if bool(mn >= 0) or bool(mx <= 0):
            I = q.integral(); t += abs(I(arb(1)) - I(arb(-1))) * arb(F.r[i])
        else: t += cheb_l1(q) * 2 * arb(F.r[i])
    return U(t)

def refaudit_transfer(r):
    """refaudit's transfer constants (code/refaudit/table.py, lines 'transfer bounds') re-evaluated with the same formulas and the same
    approximants, but kept as exact arb upper ends (table.json stores them rounded to 4 digits, which can round DOWN)."""
    D = r.D; R = r.R; a, b, h, w, p, one = D.a, D.b, D.h, D.w, D.p, D.one; zero = arb(0)
    Ae, Be, He, We = R['Aerr'], R['Berr'], R['Herr'], R['Werr']; am = a - Ae
    Hm, Lr, TVh, TE, Wm, W1, H1 = [R[k] for k in ('Hm', 'L', 'TVh', 'TE', 'Wm', 'W1', 'H1')]
    h2 = h.der().der(); w1, w2 = w.der(), w.der().der(); phi = corr(h, h, fmpq(0), one)
    r1 = add(h.scale(a), phi, 1, clip(phi.P + h.P, b, one)); e1p, e1pp = supnorm(r1.der()), supnorm(r1.der().der())
    Sw = corr(even(w), h, fmpq(0), one); r3 = add(w.scale(a), Sw, 1, clip(Sw.P + w.P, b, one)); e3p, e3pp = supnorm(r3.der()), supnorm(r3.der().der())
    jmp = lambda F: sum((up(F.f[i + 1](arb(-1)) - F.f[i](arb(1))) for i in range(len(F.f) - 1)), zero); jh, jw = jmp(h), jmp(w); eps2 = R['eps'][1]
    sup = lambda F: (lambda g: U(g[1].max(-g[0])))(rngPW(F, tol=1e-9)[1]); M2 = sup(h2); D1 = sup(w1); D2 = sup(w2)
    E1h = U((He * (2 * TVh + TE) + Ae * Lr + e1p) / am); Ls = Lr + E1h; dE = U(E1h + 2 * Ls * Be); E1ph = U(He * (2 * TVh + TE))
    E2ph = U(2 * Ls * dE + He * Ls + Hm * E1h + 2 * (jh + 2 * eps2) * Lr); E2h = U((E2ph + Ae * M2 + e1pp) / am)
    Wp = Wm + We; E1w = U((He * Wm + Hm * We + Ls * (We + 2 * Be * Wp) + Wm * dE + e3p + 2 * Wm * (jh + 2 * eps2) + Ae * D1) / am)
    E2w = U((Hm * E1w + He * D1 + Ls * (E1w + 4 * Be * D1) + D1 * dE + 2 * (We + Be * D1) * Ls + 2 * Wm * (E1h + M2 * Be) + e3pp + 2 * jw * Lr + 2 * D1 * (jh + 2 * eps2) + Ae * D2) / am)
    EF = U(We * (H1 + He) + (W1 + Be * Wm) * He + Be * Wm * Hm); EF1 = U(Ls * (We + 2 * Be * Wp) + Wm * dE + He * Wm + Hm * We + 2 * Wm * (jh + 2 * eps2))
    EF2 = U(Ls * (E1w + 4 * Be * D1) + D1 * dE + (We + Be * D1) * Ls + Wm * (E1h + M2 * Be) + He * D1 + Hm * E1w + 2 * jw * Lr + 2 * D1 * (jh + 2 * eps2))
    X = 5; W = r.W5; Rw = r.Wfull; rw, eW = _wres(D, W, Rw, verbose=False); eW1, eW2 = supnorm(rw.der()), supnorm(rw.der().der())
    W_1, W_2 = W.der(), W.der().der(); jW = jmp(W) + up(W.at(one) - w.at(one, -1))
    _, g = rngPW(W, tol=1e-12); Wx = U(g[1].max(-g[0]).max(Wm)); D1x = U(sup(W_1).max(D1)); D2x = U(sup(W_2).max(D2)); kap = U((H1 + He) / am)
    cc = U((Hm * Be * 2 * Wp + He * Wx + Ae * Wx + eW) / am); DW = We; k = 0
    while k * arb(b) < X - 1: DW = U(DW.max(kap * DW + cc)); k += 1
    EW1 = U((He * Wx + Hm * DW + 2 * Hm * DW + 4 * Be * Wx * Ls + Wx * dE + eW1 + 2 * Wx * (jh + 2 * eps2) + Ae * D1x) / am)
    EW2 = U((Hm * EW1 + He * D1x + Ls * (EW1 + 8 * Be * D1x) + D1x * dE + 2 * (DW + Be * D1x) * Ls + 2 * Wx * (E1h + M2 * Be) + eW2 + 4 * (jw + jW) * Lr + 2 * D1x * (jh + 2 * eps2) + Ae * D2x) / am)
    return dict(E1h=E1h, E2h=E2h, E1phi=E1ph, E2phi=E2ph, E1w=E1w, E2w=E2w, EF=EF, EF1=EF1, EF2=EF2, EW=DW, EW1=EW1, EW2=EW2, Aerr=Ae, Berr=Be, Herr=He, Werr=We)

def main():
    t0 = time.time(); res = {}; hum = {}
    def put(k, v, note=''):
        v = arb(v); res[k] = ser(v); s_ = v.str(8, radius=False) if v.rad() <= abs(v.mid()) * arb('1e-6') else v.str(8)
        hum[k] = s_ + ('   ' + note if note else ''); print('  %-58s %s' % (k, hum[k]), flush=True)
    r = Ref(verbose=False); B = ybuild(r); R = r.R
    a, bq, one = r.a, r.bq, r.one; ab = arb(bq); h, p = r.h, r.p
    print('loaded Ref + ybuild (%.1f s)' % (time.time() - t0), flush=True)
    # ================= 1. inputs, exact (no decimal rounding) =================
    T = refaudit_transfer(r); Tst = json.load(open(TABJ))['transfer']
    print('--- refaudit transfer constants: exact re-evaluation vs table.json (4 digits)')
    for k in ('Aerr', 'Berr', 'Herr', 'Werr', 'E1h', 'E2h', 'E1w', 'E2w', 'EW', 'EW1', 'EW2', 'E1phi', 'E2phi', 'EF', 'EF1', 'EF2'):
        st = arb(Tst[k]); put('refaudit ' + k, T[k], 'table.json %s (%s)' % (Tst[k], 'stored >= exact' if bool(st >= T[k]) else 'stored < exact: rounded DOWN by %.2e relative' % float((T[k] - st) / st)))
        assert bool(T[k] <= st * arb('1.001')), k
    Ea, Eb, Eh, Ew = T['Aerr'], T['Berr'], T['Herr'], T['Werr']; Eh1, Eh2, Ew1, Ew2 = T['E1h'], T['E2h'], T['E1w'], T['E2w']
    EWx, EW1x, EW2x = T['EW'], T['EW1'], T['EW2']
    am = L(a - Ea); om = U(1 - ab + Eb); S16 = U(16 * Eb)
    EWm, EW1m, EW2m = U(Ew.max(EWx)), U(Ew1.max(EW1x)), U(Ew2.max(EW2x))
    # ---- ref2's Ep, Ep1 (base.build_p_transfer) with the exact inputs
    e4, e4p, Pm, P1, Pd = r.e4, r.e4p, r.Pm, r.P1, r.Pd
    Hm = U(1 / a + Eh); Lh = U(2 * R['L']); TVh = R['TVh']; jh = R['jh']; eps2 = R['eps'][1]
    Ep = U(r.K * (e4 + Eh * (1 + 2 * P1) + Ea * Pm + Eb * (3 * Hm * Pm + 2 * Lh * (P1 + Eb * Pm) + Lh)))
    Ep1r = U((e4p + Eh1 * (1 + 2 * (P1 + Ep)) + 2 * TVh * Ep + Ep / am + Pm * Ea / am ** 2 + 2 * (jh + eps2) * Pm + 4 * Lh * Pm * Eb + Ea * Pd) / am)
    put('Ep (ref2 formula, exact inputs)', Ep, 'ref2 stored %.4e' % float(r.Ep)); put('Ep1 (ref2 formula, exact inputs)', Ep1r, 'ref2 stored %.4e' % float(r.Ep1))
    # ---- ref2's EY, EYx1, EYx2, EYa, EY1 (ycert.ybuild) with the exact inputs (norms of the approximants from ybuild)
    Y, Ye, RHS = B['Y'], B['Ye'], B['RHS']; er, er1, er2 = B['er'], B['er1'], B['er2']
    Ym, Y1n, Ym01, Wd, Wdd = B['Ym'], B['Y1n'], B['Ym01'], B['Wd'], B['Wdd']; Wr = B['Wr']
    Wm_ = U(sup_abs(Wr) + EWx); H1 = U(h.integral() + Eh); P1s = U(P1 + Ep); wbq = r.w.at(bq)
    ER0 = U(EWm * P1s + Wm_ * (Ep + 4 * Pm * Eb) + 4 * Wm_ * Pm * Eb); ER = U(EWm + ER0)
    JWd = U(2 * (abs(r.w.der().at(bq)) + wbq / a ** 2) + 1)
    ER1r = U(EW1m * P1s + 2.4 * Wd * Ep + 2 * Pm * Ew + 2 * wbq * Ep + 40 * Pm * Wd * Eb)
    ER2r = U(EW2m * P1s + 2.4 * Wdd * Ep + JWd * Ep + 8 * 2 * Ew1 * Pm + 2 * wbq * Ep1r + 2 * Ew * Pd + 400 * Pm * Wdd * Eb)
    Etr = U(ER + Ea * Ym01 + 2 * Eh * Y1n + 100 * Eb); Kt = U(r.Kt); EY = U(Kt * (er + Etr))
    EYx1 = U((ER + Ea * Ym + EY * H1 + Eh * Y1n + 100 * Eb) / am); EYx2 = U((ER + Ea * Ym + EY.max(EYx1) * H1 + Eh * Y1n + 100 * Eb) / am)
    EYa = U(EY.max(EYx1).max(EYx2))
    Ed1 = U(ER1r + EW1m + Ea * sup_abs(Ye.der(), bq, one) + 2 * Eh1 * Y1n + Ea / am ** 2 * Ym + 1000 * Eb); EY1r = U((er1 + 3 * EYa / am + Ed1) / am)
    for k, v, st in (('EY', EY, B['EY']), ('EYx1', EYx1, B['EYx1']), ('EYx2', EYx2, B['EYx2']), ('EYa', EYa, B['EYa']), ('EY1', EY1r, B['EY1']), ('ER1', ER1r, B['ER1']), ('ER2 (ref2, no seam terms)', ER2r, B['ER2'])):
        put(k + ' (ref2 formula, exact inputs)', v, 'ref2 %.4e' % float(st))
    # ================= 2. approximant data =================
    print('--- approximants: sups, L1 norms, jumps (exact PW)')
    b, X = bq, None
    cut = min(q for q in r.Wfull.P if q >= fmpq(13, 10)); Wc = restrict_to(r.Wfull, b, cut); We = even(Wc)   # same W~ as in rhs_pw
    X132 = fmpq(132, 100)
    h1, h2, h3 = h.der(), h.der().der(), h.der().der().der(); p1, p2, p3 = p.der(), p.der().der(), p.der().der().der()
    Y1, Y2, Y3 = Ye.der(), Ye.der().der(), Ye.der().der().der()
    Lh1 = sup_abs(h1); M2 = sup_abs(h2); M3 = sup_abs(h3); P2 = sup_abs(p2); P3 = sup_abs(p3)
    Y0m = sup_abs(Ye); Y1m = sup_abs(Y1); Y2m = sup_abs(Y2); Y3m = sup_abs(Y3)
    Wf = r.Wfull; W0m = sup_abs(Wf, b, X132); W1m = sup_abs(Wf.der(), b, X132); W2m = sup_abs(Wf.der().der(), b, X132); W3m = sup_abs(Wf.der().der().der(), b, X132)
    l1h1 = l1_tight(h1); l1h2 = l1_tight(h2); l1p = U(l1_tight(p).min(P1)); l1Y = l1_tight(Ye)
    c104 = fmpq(104, 100)
    l1We1 = l1_tight(We.der(), -c104, c104); l1We2 = l1_tight(We.der().der(), -c104, c104)
    for k, v in (("sup|h~'|", Lh1), ("sup|h~''|", M2), ("sup|h~'''|", M3), ('sup|p~|', Pm), ("sup|p~'|", Pd), ("sup|p~''|", P2), ("sup|p~'''|", P3),
                 ('sup|Y~|', Y0m), ("sup|Y~'|", Y1m), ("sup|Y~''|", Y2m), ("sup|Y~'''|", Y3m), ('sup|W~| [b,1.32]', W0m), ("sup|W~'| [b,1.32]", W1m),
                 ("sup|W~''| [b,1.32]", W2m), ("sup|W~'''| [b,1.32]", W3m), ("int|h~'|", l1h1), ("int|h~''|", l1h2), ('int|p~|', l1p), ('int|Y~|', l1Y),
                 ("int|We~'| on [-1.04,1.04]", l1We1), ("int|We~''| on [-1.04,1.04]", l1We2)):
        put('approx ' + k, v)
    e4pp = supnorm(add(add(corr(h, p, b, one), corr(p, h, b, one), 1), add(p.scale(a), h, 1), 1).der().der())
    put("e4'' = sup|r4''|, r4 = a~p~ + S_h~ p~ + h~ (new)", e4pp); put("er'' = sup|residual''| of Y~ on [b,1] (ref2's er2)", er2)
    put('e4 (ref2)', e4); put("e4' (ref2)", e4p); put('er (ref2)', er); put("er' (ref2)", er1)
    # jumps: main (true break points) and seams (everything else)
    pb = p.at(b); hpb = h1.at(b); wb = wbq; Yb = Ye.at(b)
    j0hs = jsum(h, 0, {b, one}); j1hs = jsum(h, 1, {b}); j0ps = jsum(p, 0, {b, one}); j1ps = jsum(p, 1, {b, one - b})
    j0Ys = jsum(Ye, 0, {b, fmpq(6, 5)})
    mainW0 = {b, -b, cut, -cut}; mainW1 = {b, -b, 1 - b, b - 1, 1 + b, -1 - b, cut, -cut}
    j0Ws = jsum(We, 0, mainW0); j1Ws = jsum(We, 1, mainW1)
    J1Wm = {x: jat(We, 1, x) for x in (b, -b, 1 - b, b - 1, 1 + b, -1 - b)}
    dJ1 = U(abs(J1Wm[1 - b] + wb / a ** 2).max(abs(J1Wm[b - 1] + wb / a ** 2)))      # defect of the jumps of W~' at +-(1-b~)  (exact: -w(b)/a^2)
    dJ2 = U(abs(J1Wm[1 + b] - wb / a ** 2).max(abs(J1Wm[-1 - b] - wb / a ** 2)))      # at +-(1+b~)  (exact: +w(b)/a^2)
    dJp = U(abs(jat(p, 1, 1 - b) + pb / a ** 2))                                        # jump of p~' at 1-b~ (exact: -p(b+)/a^2)
    hp1b = U(abs(h1.at(1 - b, -1)))                                                     # |h~'(1-b~-)| (exact h'(1-b-) = 0)
    for k, v in (('sum |value jumps| of h~ (seams, b~ excl.)', j0hs), ("sum |jumps of h~'| (b~ excl.)", j1hs), ('h~(b~+) = eps2', eps2),
                 ('sum |value jumps| of p~ (seams)', j0ps), ("sum |jumps of p~'| (seams)", j1ps), ('sum |value jumps| of Y~ (seams)', j0Ys),
                 ('sum |value jumps| of We~ (seams)', j0Ws), ("sum |jumps of We~'| (seams)", j1Ws), ("defect of jump of W~' at 1-b~ vs -w(b)/a^2", dJ1),
                 ("defect of jump of W~' at 1+b~ vs +w(b)/a^2", dJ2), ("defect of jump of p~' at 1-b~ vs -p(b+)/a^2", dJp), ("|h~'(1-b~-)|", hp1b)):
        put(k, v)
    # ================= 3. genuine a-priori sups of the EXACT functions (crude chain, note section 2) =================
    print('--- genuine a-priori bounds for the exact functions (identities of note 2.2; no approximant sup is used as a stand-in)')
    Kop, Ktop = U(R['K']), U(R['Kt']); TVhs = U(R['TVh'] + R['TE'])                 # TV(h*) <= TV(h~) + TV(h*-h~)  (refaudit certify)
    S0h = U(R['Hm'] + Eh); S1h = U(S0h * TVhs / am); S2h = U(S1h * (TVhs + 1 / am) / am); S3h = U(S2h * (TVhs + 1 / am) / am)
    H1s = U(R['H1'] + Eh); JS2h = U(S2h + S1h / am ** 2)
    S0p = U(Pm + Ep); S0pK = U(Kop * S0h)
    S1p = U((S1h + 2 * TVhs * S0p + S0p / am) / am)
    S2p = U((S2h + TVhs * S1p + om * S1p * S1h + S0p * S1h + S1h / am ** 2 + S1p / am) / am)
    S3p = U((S3h + TVhs * S2p + S0p * S1h / am ** 2 + om * S1p * S2h + S0p * S2h + S2h / am ** 2 + S2p / am) / am)
    S0W1 = Ktop; S0W2 = U(S0W1.max((1 + H1s * S0W1) / am)); S0W = U(S0W2.max((1 + H1s * S0W2) / am))     # [b,1], [b,1+b], [b,1+2b] (contains [b,1.32])
    S1W = U(S0W * (TVhs + 1 / am) / am); S2W = U((S0W * om * S2h + S1h * S0W + S1W / am) / am)
    S3W = U((S0W * om * S3h + S0W * JS2h + S1h * S1W + S2W / am) / am)
    n1p = U(om * S0p); J0p = U(S0p + 1 / am ** 2); J1p = U(S1p + S0p / am ** 2); J2p = U(2 * S2p)
    S0Wp = U(S0W * n1p); S1Wp = U(S0W * om * S1p + S0W * J0p); S2Wp = U(S0W * om * S2p + S0W * J1p + S1W * J0p)
    S3Wp = U(S0W * om * S3p + S0W * J2p + S1W * J1p + S2W * J0p)
    S0R, S1R, S2R, S3R = U(S0W + S0Wp), U(S1W + S1Wp), U(S2W + S2Wp), U(S3W + S3Wp)
    S0Y1 = U(Ktop * S0R); S0Y2 = U(S0Y1.max((S0R + H1s * S0Y1) / am)); S0Y = U(S0Y2.max((S0R + H1s * S0Y2) / am))
    S1Y = U((S1R + 2 * S0Y * TVhs + S0Y / am) / am)
    S2Y = U((S2R + 2 * S0Y * om * S2h + S1h * S0Y + S1Y / am) / am)
    S3Y = U((S3R + 2 * S0Y * om * S3h + 2 * S0Y * JS2h + S1h * S1Y + S2Y / am) / am)
    S0phi = U(S0h * H1s); S1phi = U(S0h * TVhs + S0h / am); S2phi = U(S1h * TVhs + S1h / am)
    S0STY = U(2 * S0Y * H1s); S1STY = U(2 * S0Y * TVhs + S0Y / am); S2STY = U(2 * S0Y * om * S2h + S1h * S0Y + S1Y / am)
    S0z, S1z, S2z = U(S0Wp + S0STY), U(S1Wp + S1STY), U(S2Wp + S2STY)
    crude = dict(h=(S0h, S1h, S2h, S3h), p=(S0p, S1p, S2p, S3p), W=(S0W, S1W, S2W, S3W), Wp=(S0Wp, S1Wp, S2Wp, S3Wp), R=(S0R, S1R, S2R, S3R),
                 Y=(S0Y, S1Y, S2Y, S3Y), phi=(S0phi, S1phi, S2phi), zeta=(S0z, S1z, S2z))
    for nm, vals in crude.items():
        for j, v in enumerate(vals): put('crude genuine sup|%s*^(%d)|' % (nm, j), v)
    put('check: K |h*| (alternative bound of sup|p*|)', S0pK)
    # tightened genuine sups (value of the approximant + transfer constant + 16 Eb x crude next-derivative bound; note 2.3)
    S0ht, S1ht, S2ht = U(Hm + Eh + S16 * S1h), U(Lh1 + Eh1 + S16 * S2h), U(M2 + Eh2 + S16 * S3h)
    S0pt = U(S0p)
    # ================= 4. cross-checks of the first-derivative bounds (note 3.3) =================
    S1ht_ = U(S1ht.min(S1h))
    L1dh1 = U(om * Eh1 + 2 * S16 * (S1ht_ + Lh1))                     # int |h*' - h~'| over R
    L1dp0 = U(om * Ep + S16 * (S0p + Pm))                             # int |p* - p~| over R
    tau1 = U(eps2 * Pm + 2 * j0hs * Pm)
    Ep1x = U((e4p + Ea * Pd + Eh1 + L1dh1 * (S0p + Pm) + L1dp0 * (Lh1 + S1ht_) + S0p * Ea / am ** 2 + Ep / am + tau1) / am)
    Ep1 = U(Ep1r.max(Ep1x))
    put("Ep1' (own derivation, note 3.3)", Ep1x); put('Ep1 used = max(ref2 formula, own)', Ep1)
    S1pt = U(Pd + Ep1 + S16 * S2p)
    # ---- Delta R' and EY1' (own)
    S0Yt = U(Y0m + EYa + S16 * S1Y); S1Wt = U(W1m + EW1m + S16 * S2W); S0Wt = U(W0m + EWm + S16 * S1W)
    dwb = U(Ew + S16 * (S1Wt + W1m))                                   # |w*(b*) - w~(b~)|
    n1ps = U(l1p + om * Ep + S16 * (S0p + Pm))                         # int |p*|
    S1pt_ = U(S1pt.min(S1p)); shiftp = U(Ep + S16 * (S1pt_ + Pd) + j0ps)  # |p*(x-c*)-p~(x-c~)|, c = +-b, +-(1-b), +-(1+b) (strip walk included)
    dWp1 = U(EW1m * n1ps + 6 * S16 * (S1Wt + W1m) * S0p + l1We1 * Ep + W1m * S16 * (S0p + Pm) + 2 * (dwb * S0p + wb * shiftp) + j0Ws * Pm)
    dR1 = U(EW1m + dWp1)                                               # |R*' - R~'| = |W*'-W~'| + |(W*p)*' - (W*p)~'|
    L1h1s = U(l1h1 + L1dh1)                                            # int |h*'|
    U1 = U(EYa * L1h1s + S16 * (S0Yt + Y0m) * S1ht_ + l1Y * Eh1 + Y0m * 2 * S16 * (S1ht_ + Lh1))
    U3 = U(Ea / am ** 2 * S0Yt + EYa / am); tauY1 = U((jsum(h, 0, {one})) * 2 * Y0m)
    EY1x = U((dR1 + er1 + 2 * U1 + U3 + tauY1 + Ea * Y1m) / am); EY1 = U(EY1r.max(EY1x))
    put("Delta(W*p)' (own, with W~ seam terms)", dWp1, 'ref2 ER1 %.4e' % float(ER1r)); put("Delta R' (own)", dR1); put("EY1' (own derivation, note 3.3)", EY1x); put('EY1 used = max(ref2 formula, own)', EY1)
    S1Yt = U(Y1m + EY1 + S16 * S2Y)
    # ================= 5. Ep2 = bound of |p*'' - p~''| on [b,1] off the strips at b, 1-b (note 3.1) =================
    print("--- Ep2: |p*'' - p~''| on (b,1) off the strips at b, 1-b")
    S2ht_ = U(S2ht.min(S2h)); dpb = U(Ep + S16 * (S1pt_ + Pd))        # |p*(b*+) - p~(b~+)|
    L1dp1 = U(om * Ep1 + 2 * S16 * (S1pt_ + Pd))                       # int |p*' - p~'| over R
    T23 = U(L1dh1 * (S1pt_ + Pd) + L1dp1 * (Lh1 + S1ht_))
    T4 = U(dpb * S1ht_ + Pm * (Eh1 + Eb * M2 + j1hs + 18 * Eb * (S2ht_ + M2) + hp1b))
    T5 = U(2 * Ea / am ** 3 * S1ht_ + Eh1 / am ** 2); T6 = U(Ea / am ** 2 * S1pt_ + Ep1 / am)
    tau = U(eps2 * Pd + 2 * j0hs * Pd + 2 * j0ps * Lh1)
    Ep2 = U((e4pp + Ea * P2 + Eh2 + T23 + T4 + T5 + T6 + tau) / am)
    for k, v in (("e4''", e4pp), ('Ea sup|p~\'\'|', Ea * P2), ("Eh2 (h'')", Eh2), ('T2+T3 (correlations)', T23), ("T4 (p(b+) h'(b+t))", T4), ("T5 (h'(1-t)/a^2)", T5),
                 ("T6 (p'(1-t)/a)", T6), ('tau (seams of h~, p~)', tau)):
        put('  Ep2 term ' + k, v)
    put("Ep2 >= |p*''-p~''| on (b,1) off strips", Ep2); assert bool(Ep2 < arb('1e-8'))
    S2pt = U(P2 + Ep2 + S16 * S3p); S3ext_p = sup_ext(p3, S16)
    put("tight genuine sup|p*''| (inside strips too)", S2pt); put("strip constant for p'' (ref2 1.2 style): Ep2 + 16Eb (S3 + sup|p~'''| ext)", U(Ep2 + S16 * (S3p + S3ext_p)))
    # ================= 6. Delta R'' and EY2 (note 3.2) =================
    print("--- Delta R'' and EY2: |Y*'' - Y~''| on (b,1.2) off the strips at b, 2b, 1-2b, 1-b, 1+b")
    S2Wt = U(W2m + EW2m + S16 * S3W)
    mJ = [(x, abs(J1Wm[x])) for x in (b, -b, 1 - b, b - 1, 1 + b, -1 - b)]
    dJb = U(Ew1 + S16 * (S2Wt + W2m))                                  # |w*'(b*+) - w~'(b~+)|
    dJ12 = U(dwb / am ** 2 + wb * 2 * Ea / am ** 3)                     # |w*(b*)/a*^2 - w~(b~)/a~^2|
    sJ1 = arb(0)
    for x, Jv in mJ:
        dJ = dJb if x in (b, -b) else (U(dJ12 + dJ1) if x in (1 - b, b - 1) else U(dJ12 + dJ2))
        sJ1 += dJ * S0p + Jv * shiftp
    sJ1 = U(sJ1)
    A_W = EW2m
    A_int1 = U(EW2m * n1ps + 6 * S16 * (S2Wt + W2m) * S0p)
    A_int2 = U(l1We2 * Ep + W2m * S16 * (S0p + Pm))
    A_J0 = U(2 * (dwb * S1pt_ + wb * (Ep1 + S16 * (S2pt + P2) + j1ps)))
    tauW = U(j1Ws * Pm + j0Ws * Pd)
    dWp2 = U(A_int1 + A_int2 + sJ1 + A_J0 + tauW); dR2 = U(A_W + dWp2)
    for k, v in (("W*''-W~''", A_W), ("int (We*''-We~'') p*", A_int1), ("int We~'' (p*-p~)", A_int2), ('jumps of We\' x p', sJ1), ("w(b) x p'", A_J0), ('W~ seams', tauW)):
        put('  Delta R\'\' term ' + k, v)
    put("Delta(W*p)'' >= |(W*p)*''-(W*p)~''| off strips (with seams)", dWp2, 'ref2 ER2 (no seam terms) %.4e' % float(ER2r))
    put("Delta R'' >= |R*''-R~''| off strips", dR2)
    L1h2s = U(l1h2 + om * Eh2 + 2 * S16 * (S2ht_ + M2))                 # int |h*''|
    S1Yt_ = U(S1Yt.min(S1Y))
    V1 = U(EYa * L1h2s + S16 * (S0Yt + Y0m) * S2ht_ + l1Y * Eh2 + Y0m * 2 * S16 * (S2ht_ + M2))
    V3 = U((Eh1 + S16 * (S2ht_ + M2)) * S0Yt + abs(hpb) * (EYa + S16 * (S1Yt_ + Y1m) + j0Ys))
    V45 = U(Ea / am ** 2 * S1Yt_ + EY1 / am)
    tauY = U(jsum(h, 1, {b}) * 2 * Y0m + jsum(h, 0, {one}) * 2 * Y1m)
    EY2 = U((dR2 + er2 + 2 * V1 + V3 + V45 + tauY + Ea * Y2m) / am)
    for k, v in (("Delta R''", dR2), ("er''", er2), ("Y*h'' and Y o h'' (each)", V1), ("h'(b+) Y(x-b)", V3), ("Y'(x-1)/a, Y'(1-x)/a", V45), ('h~ seams', tauY), ("Ea sup|Y~''|", Ea * Y2m)):
        put('  EY2 term ' + k, v)
    put("EY2 >= |Y*''-Y~''| on (b,1.2) off strips", EY2); assert bool(EY2 < arb('1e-8'))
    S2Yt = U(Y2m + EY2 + S16 * S3Y); S3ext_Y = sup_ext(Y3, S16)
    put("tight genuine sup|Y*''| (inside strips too)", S2Yt); put("strip constant for Y'' (ref2 1.2 style): EY2 + 16Eb (S3 + sup|Y~'''| ext)", U(EY2 + S16 * (S3Y + S3ext_Y)))
    # ================= 7. tight genuine sups (all) and the stand-in checks of fix3s / core-01 / ref2 1.2 =================
    print('--- tight genuine sups of the exact functions (approximant sup + transfer + 16 Eb x crude next derivative)')
    tight = {"h": (S0ht, S1ht, S2ht), "p": (S0pt, S1pt, S2pt), "W [b,1.32]": (S0Wt, S1Wt, S2Wt), "Y": (S0Yt, S1Yt, S2Yt)}
    for nm, vals in tight.items():
        for j, v in enumerate(vals): put('tight genuine sup|%s*^(%d)|' % (nm, j), v)
    # fix3s (transfer.py): DEL1 = 1e-20 must dominate E + 16 Eb x (exact sup of the next derivative); fix3s used (approximant sup + 1000)
    W12 = fmpq(12, 10); Wd12 = sup_abs(Wc.der(), b, W12); Wdd12 = sup_abs(Wc.der().der(), b, W12)
    chk = [('W value', EWx, S1Wt, Wd12 + 1000), ('Y value', EYa, S1Yt, Y1m + 1000), ('h value', Eh, S1ht, Lh1 + 1000), ('p value', Ep, S1pt, Pd + 1000),
           ("W'", EW1x + Ew1, S2Wt, Wdd12 + 1000), ("Y'", EY1, S2Yt, Y2m + 1000), ("h'", Eh1, S2ht, M2 + 1000), ("p'", Ep1, S2pt, P2 + 1000)]
    worst = arb(0)
    for nm, E, Sg, Sst in chk:
        v = U(E + S16 * Sg); worst = worst.max(v); assert bool(Sg <= Sst), nm
        put('fix3s DEL1 check %s: E + 16Eb x genuine sup' % nm, v, 'genuine sup %.6g <= fix3s stand-in %.6g' % (float(Sg), float(Sst)))
    put('fix3s: max over the sup constants (must be < DEL1 = 1e-20)', worst); assert bool(worst < arb('1e-20'))
    # core-01 2.2: base sups used in its strip term must be <= M* = 91.67 (h, w, W on [b,1.32], phi, zeta^ for j <= 2; p, Y for j <= 1)
    phi = corr(h, h, fmpq(0), one); zF = None
    phi_s = [sup_abs(phi), sup_abs(phi.der()), sup_abs(phi.der().der())]
    E1phi, E2phi = T['E1phi'], T['E2phi']
    Ephi0 = U(Eh * (S0h + Hm))                                          # |phi* - phi~| <= |h*-h~|_1 (sup|h*| + sup|h~|), |h*-h~| <= Eh on (0,1)
    S3phi = U(S2h * (TVhs + 1 / am))                                    # a.e.: phi''' = -int h' h''(.+t) - h''(1-t)/a on (0,1)
    phi_t = [U(phi_s[0] + Ephi0 + S16 * S1phi), U(phi_s[1] + E1phi + S16 * S2phi), U(phi_s[2] + E2phi + S16 * S3phi)]
    # zeta^ (ref2 ycert: zF = W*p - S_h^T Y on (0,1.2]): approximant sups + ref2's EzF, Ez1, Ez2
    X2 = fmpq(6, 5); WpF = corr(We, p, fmpq(0), X2); Sh = add(corr(Ye.reflect(), h, fmpq(0), X2), corr(Ye, h, fmpq(0), X2), 1)
    zF = add(WpF, Sh, -1, clip(merge(WpF.P, Sh.P), fmpq(0), X2))
    z_s = [sup_abs(zF), sup_abs(zF.der()), sup_abs(zF.der().der())]
    # ref2's zeta^ error constants (ycert.run) re-evaluated with the exact inputs, using the own Delta R', Delta R'' (which contain ref2's ER1, ER2 plus
    # the W~ seam terms and W' / W'' themselves) and EY1 used
    Ez0 = U((a + Ea) * EYa + Ea * Ym + EWm + 100 * Eb); EzF = U(ER0 + EYa * 2 * H1 + 2 * Eh * Y1n + 100 * Eb)
    Ez1 = U(dWp1 + 3 * EYa / am + 2 * Eh1 * Y1n + Ea / am ** 2 * Ym + 1000 * Eb)
    Ih2 = U(M2 * (1 - ab) + Eh2)
    Ez2r = U(dWp2 + EYa * (2 * Ih2 + abs(hpb) + Eh1) + EY1r / am + 2 * Eh2 * Y1n + 2 * Eh1 * Ym + 4 * Ea * Y1m + 10 ** 4 * Eb)
    Ez2 = U(dWp2 + EYa * (2 * Ih2 + abs(hpb) + Eh1) + EY1 / am + 2 * Eh2 * Y1n + 2 * Eh1 * Ym + 4 * Ea * Y1m + 10 ** 4 * Eb)
    for k, v, st in (('Ez0', Ez0, '9.15e-26'), ('EzF', EzF, '2.714e-25'), ('Ez1', Ez1, '7.319e-25'), ('Ez2 with ref2 EY1', Ez2r, '4.979e-24'), ('Ez2 with EY1 used', Ez2, '4.979e-24')):
        put(k + ' (ref2 formula, exact inputs, own Delta R)', v, 'ref2-01: %s' % st)
    S3STY = U(2 * S0Y * om * S3h + 2 * S0Y * JS2h + S1h * S1Y + S2Y / am); S3z = U(S3Wp + S3STY)
    z_t = [U(z_s[0] + EzF + S16 * S1z), U(z_s[1] + Ez1 + S16 * S2z), U(z_s[2] + Ez2 + S16 * S3z)]
    tight.update({'phi': tuple(phi_t), 'zeta^ (0,1.2]': tuple(z_t)})
    Mstar = arb('91.67')
    core = [('h', S0ht), ("h'", S1ht), ("h''", S2ht), ('W', S0Wt), ("W'", S1Wt), ("W''", S2Wt), ('p', S0pt), ("p'", S1pt), ('Y', S0Yt), ("Y'", S1Yt),
            ('phi', phi_t[0]), ("phi'", phi_t[1]), ("phi''", phi_t[2]), ('zeta^', z_t[0]), ("zeta^'", z_t[1]), ("zeta^''", z_t[2])]
    for nm, v in core: put('core-01 M* check: tight genuine sup %s' % nm, v, '<= 91.67' if bool(v <= Mstar) else '> 91.67'); assert bool(v <= Mstar), nm
    # ---- summary
    summ = dict(Ea=Ea, Eb=Eb, Eh=Eh, Eh1=Eh1, Eh2=Eh2, Ew=Ew, Ew1=Ew1, Ew2=Ew2, EW=EWx, EW1=EW1x, EW2=EW2x, EWm=EWm, EW1m=EW1m, EW2m=EW2m, Ep=Ep, Ep1=Ep1, Ep2=Ep2,
                EY=EY, EYa=EYa, EY1=EY1, EY2=EY2, dR1=dR1, dR2=dR2, dWp1=dWp1, dWp2=dWp2, Ez2r=Ez2r, EY1r=EY1r, Ep1r=Ep1r, Ez0=Ez0, EzF=EzF, Ez1=Ez1, Ez2=Ez2, ER0=ER0, dwb=dwb, er2=er2, e4pp=e4pp, am=am, om=om, E1phi=E1phi, E2phi=E2phi, EF=T['EF'], EF1=T['EF1'], EF2=T['EF2'])
    res['summary'] = {k: ser(v) for k, v in summ.items()}; hum['summary'] = {k: arb(v).str(5, radius=False) for k, v in summ.items()}
    res['crude'] = {k: [ser(x) for x in v] for k, v in crude.items()}; res['tight'] = {k: [ser(x) for x in v] for k, v in tight.items()}
    res['approx'] = {k: ser(v) for k, v in dict(Hm=Hm, L=Lh1, M2=M2, M3=M3, Pm=Pm, Pd=Pd, P2=P2, P3=P3, Y0m=Y0m, Y1m=Y1m, Y2m=Y2m, Y3m=Y3m, W0m=W0m, W1m=W1m, W2m=W2m, W3m=W3m,
                                                  l1h1=l1h1, l1h2=l1h2, l1p=l1p, l1Y=l1Y, l1We1=l1We1, l1We2=l1We2, wb=wb, Yb=Yb, pb=pb, hpb=hpb, j0Ys=j0Ys, j0ps=j0ps, j1ps=j1ps,
                                                  j0hs=j0hs, j1hs=j1hs, j0Ws=j0Ws, j1Ws=j1Ws, eps2=eps2).items()}
    res['time'] = time.time() - t0
    json.dump(dict(res=res, readable=hum), open(OUT + 'xfer.json', 'w'), indent=0)
    print('done %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
