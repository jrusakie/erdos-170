# Erdos Problem 170, certificate package.  Piece loose5: Appendix I; verify.py group(s): transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""loose5/wfour.py -- item (3): a-priori bounds for the EXACT functions h*, W*, p*, Y*, zeta^*, phi* one or two orders above the transfer order,
valid everywhere off the true break points (inside the strips too).  In particular |W*''''| on (b*,5) (hypothesis H5 of coreT4-01 assumed <= 1e4) and
|h*'''| <= 38.6, |W*'''| <= 59.8 (which coreT4-01 took from refaudit-01, where they are sups of the APPROXIMANTS' third derivatives).
Note [loose5-01], part 3 (names as there).  Arithmetic: arb balls on exact piecewise polynomials; every constant is an upper end.
Inputs: refaudit's approximants, transfer constants and certified values (w(b+), w'(b+)), ref2's Ep, EYa and Y~ -- all read-only.
Writes data/loose5/wfour.json (stdout -> wfour.log)."""
import sys, json, time
sys.dont_write_bytecode = True
ROOT = '.'
sys.path.insert(0, ROOT + '/code/ref2')
from ycert import *
OUTL = ROOT + '/data/loose5/'

def l1p(F):
    """upper bound of int |F|: exact |integral| on pieces of certified constant sign, Chebyshev-l1 on the others"""
    t = arb(0)
    for i, q in enumerate(F.f):
        mn, mx = rng(q, 1e-12)
        if bool(mn >= 0) or bool(mx <= 0): I = q.integral(); t += abs(I(arb(1)) - I(arb(-1))) * arb(F.r[i])
        else: t += cheb_l1(q) * 2 * arb(F.r[i])
    return U(t)

def main():
    t0 = time.time(); out = {}
    def put(k, v, note=''):
        v = U(arb(v)); out[k] = up_str(v); print('  %-46s <= %-16s %s' % (k, out[k], note), flush=True); return v
    def up_str(v, d=7):
        """decimal string with d significant digits, rounded UP (checked)"""
        f = float(v)
        if f == 0: return '0'
        import math
        e = math.floor(math.log10(abs(f))) - d + 1
        n = int(math.floor(f / 10.0 ** e)) - 1
        while not bool(arb(n) * arb(10) ** e >= v): n += 1
        return '%de%d' % (n, e) if e < -12 or e > 6 else ('%.*f' % (max(0, -e), n * 10.0 ** e))
    r = Ref(verbose=False); B = ybuild(r); R = r.R; a, bq, one = r.a, r.bq, r.one; ab = arb(bq)
    T = json.load(open(TAB)); K1 = arb('1.001')                                  # table.json stores 4 digits, rounded to nearest: the factor 1.001 dominates the rounding
    tr = {k: U(arb(v) * K1) for k, v in T['transfer'].items()}; tab = {k: arb(v['hi']) for k, v in T['table'].items()}
    Ea, Eb, Eh, Ew = U(R['Aerr']), U(R['Berr']), U(R['Herr']), U(R['Werr'])
    for k, v in (('Aerr', Ea), ('Berr', Eb), ('Herr', Eh), ('Werr', Ew)): assert bool(v <= tr[k])
    Eh1, Eh2, Ew1, Ew2, EW, EW1, EW2 = [tr[k] for k in ('E1h', 'E2h', 'E1w', 'E2w', 'EW', 'EW1', 'EW2')]
    Ep, EYa = U(r.Ep * K1), U(B['EYa'] * K1)
    am = L(a - Ea); om = U(16 * Eb)                                                # om: every point of a strip {|x-beta~| <= 8 Eb} is within 16 Eb of a strip edge on the same side of beta*
    h, w, p, Ye = r.h, r.w, r.p, B['Ye']; h1, h2 = h.der(), h.der().der()
    W5 = r.Wfull; W1, W2 = W5.der(), W5.der().der()
    s0h, s1h, s2h = sup_abs(h), sup_abs(h1), sup_abs(h2); s0W, s1W, s2W = sup_abs(W5), sup_abs(W1), sup_abs(W2)
    wb = U(tab['w(b+)']); w1 = U(tab["w'(b+)"])                                    # certified upper ends of w*(b*+), w*'(b*+) (refaudit table)
    print('b* in b~ +- %s, a* >= %s, 1/a* <= %s' % (Eb.str(5), am.str(8), U(1 / am).str(10)))
    # strips: on (-5,5) every break of order <= 3 of W* (and of h*) is within 3 Eb of its label point (part 2 with X = 5); W*' jumps only at +-b, +-(1-b), +-(1+b)
    from breaks import Alg, sets, name
    al = Alg(bq, Eb, 3); S5 = sets(al, 3, X=(5, 0, 0)); km = max(abs(x[1]) for f in ('h', 'W', 'p') for A in S5[f] for x in A); assert km <= 3
    assert S5['W'][1] == {(0, 1, 0), (0, -1, 0), (1, -1, 0), (-1, 1, 0), (1, 1, 0), (-1, -1, 0)}; P5 = set(W5.P); assert all(al.rat(x) in P5 for A in S5['W'] for x in A if al.lt((0, 0, 0), x))
    T5 = sorted(set().union(*S5['W']), key=lambda x: float(al.val(x))); sep = min(float(L(al.val(y) - al.val(x))) for x, y in zip(T5[:-1], T5[1:]))
    print('  W* on (-5,5), orders <= 3: %d label points, max|k| = %d, min separation %.4f, W\'* jumps at: %s' % (len(T5), km, sep, sorted(name(x) for x in S5['W'][1]))); assert sep > 1e-3
    out['W on (-5,5)'] = dict(labels=[name(x) for x in T5], max_k=km, min_separation=sep)
    # ------------------------------------------------------------------ h (note 3.2)
    L1h = put('L1h  >= int|h*\'|  (TV(h*) on R minus the jump at 1)', R['TVh'] + R['TE'] - 1 / (a + Ea))
    kap = U((L1h + 1 / am) / am)                                                    # |h'''| <= kap sup|h''|
    A1, A2 = U(s1h + Eh1), U(s2h + Eh2); den = L(1 - om * kap); assert bool(den > 0)
    H2 = put("H2 >= sup|h*''| off {b,1-b}", A2 / den); H1 = put("H1 >= sup|h*'|", A1 + om * H2); H3c = put("H3c >= sup|h*'''| (crude)", kap * H2)
    L1h2 = put("L1h2 >= int|h*''|", l1p(h2) + Eh2 + 2 * om * (H2 + s2h))
    def H4of(H3): return U((L1h2 * H2 + H1 * H2 + H3 / am) / am)
    H4 = put("H4c >= sup|h*''''| (crude)", H4of(H3c))
    # tight h''': a h''' = int h'(x)h''(x+t)dx + h''(1-t)/a on (b,1-b)
    D1 = U(Eh1 + 2 * om * (H1 + s1h)); D2 = U(Eh2 + 2 * om * (H2 + s2h))                 # |h*'-h~'|_1, |h*''-h~''|_1
    e1 = one - bq; C = corr(h1, h2, bq, e1); hr = PW([1 - q for q in h2.P[::-1]], h2.reflect().f)     # t -> h~''(1-t)
    Gh = add(C, restrict_to(hr, bq, e1), 1 / a, clip(merge(C.P, hr.P), bq, e1)); sG = sup_abs(Gh)
    dG = U(D1 * H2 + s1h * D2 + Eh2 / am + s2h * Ea / am ** 2)
    put("Delta_h (transfer of a h''')", dG)
    H3 = put("H3 >= sup|h*'''| (tight, everywhere off breaks)", (sG + dG) / am + om * H4, 'coreT4 uses 38.6'); assert bool(H3 <= arb('38.6'))
    H4 = put("H4 >= sup|h*''''| off {b,1-2b,1-b}", H4of(H3), 'coreT4 uses 355.6 (near b)'); assert bool(H4 <= arb('355.6'))
    # ------------------------------------------------------------------ W on (-5,5) (note 3.3)
    B0, B1, B2 = U(s0W + Ew.max(EW)), U(s1W + Ew1.max(EW1)), U(s2W + Ew2.max(EW2))
    c1, c2, c3 = U((L1h2 + H1) / am), U(2 * wb * H2 / am), U(1 / am ** 2)            # |W'''| <= c1 N1 + c2 + c3 N2
    den = L(1 - om * (c3 + om * c1)); assert bool(den > 0)
    N2 = put("N2 >= sup|W*''| on (-5,5) off breaks", (B2 + om * (c1 * B1 + c2)) / den); N1 = put("N1 >= sup|W*'|", B1 + om * N2); N0 = put('N0 >= sup|W*|', B0 + om * N1)
    N3c = put("N3c >= sup|W*'''| on (-5,5) (crude)", c1 * N1 + c2 + c3 * N2)
    J1 = put("J1 >= sum of |jumps of W*'| (+-b, +-(1-b), +-(1+b))", 2 * w1 + 4 * wb / am ** 2)
    def N4of(N3, H3): return U((L1h2 * N2 + J1 * H2 + H1 * N2 + 2 * wb * H3 + N3 / am) / am)
    N4 = put("N4 >= sup|W*''''| on (-5,5) off breaks", N4of(N3c, H3), 'coreT4 assumes 1e4'); assert bool(N4 <= arb('1e4'))
    for k, v in (("h''*W''", L1h2 * N2 / am), ("jumps of W' x h''", J1 * H2 / am), ("h'(b+) W''(x-b)", H1 * N2 / am), ("w(b) h'''(x-+b)", 2 * wb * H3 / am), ("W'''(x-1)/a", N3c / am ** 2)): put('   N4 term ' + k, v)
    # tight W''' on (b,1+2b] and on (b,5]
    cut = min(q for q in W5.P if q >= fmpq(13, 10)); assert cut == 1 + 2 * bq
    sh = lambda F, x: PW([q + x for q in F.P], F.f)                                 # s -> F(s-x)
    h1b = h1.at(bq); wbt = w.at(bq); EWm1, EWm2 = U(Ew1.max(EW1)), U(Ew2.max(EW2)); s3h = sup_abs(h2.der())
    DW1 = U(3 * EWm1 + 2 * len(T5) * om * (N1 + s1W))                               # |W*'-W~'|_1 on any window of length < 3 (all strips of (-5,5) counted, with a factor 2)
    dh1b, dwb = U(Eh1 + om * (H2 + s2h)), U(Ew + om * (N1 + s1W))
    def tight(end):
        We = even(restrict_to(W5, bq, end)); We1, We2 = We.der(), We.der().der()
        Cw = corr(We1.reflect(), h2, bq, end)                                       # int We'(s) h''(x-s) ds
        cells = clip(merge(Cw.P, sh(We1, bq).P, sh(h2, bq).P, sh(h2, -bq).P, sh(We2, one).P), bq, end)
        G = add(Cw, sh(We1, bq), h1b, cells); G = add(G, sh(h2, bq), wbt, cells); G = add(G, sh(h2, -bq), -wbt, cells); G = add(G, sh(We2, one), -1 / a, cells)
        s2wc, s3W = sup_abs(We2), sup_abs(We2.der())                                # pointwise transfers at x-b, x+b, x-1 also when that point lies in a strip where the function does not jump: + om (sup next derivatives)
        d = U(D2 * N1 + s2h * DW1 + dh1b * N1 + h1b * (EWm1 + om * (N2 + s2W) + Eb * N2) + 2 * dwb * H2 + 2 * wbt * (Eh2 + om * (H3 + s3h) + Eb * H3) + (EWm2 + om * (N3c + s3W)) / am + s2wc * Ea / am ** 2)
        return G, d
    GW, dGW = tight(cut); put("Delta_W (transfer of a W''')", dGW)
    N3 = put("N3 >= sup|W*'''| on (b,1+2b) (tight, everywhere off breaks)", (sup_abs(GW) + dGW) / am + 4 * om * N4, 'coreT4 uses 59.8'); assert bool(N3 <= arb('59.8'))
    G5, dG5 = tight(fmpq(5)); N35 = put("N35 >= sup|W*'''| on (1,5) (tight, everywhere off breaks)", (sup_abs(G5, one, fmpq(5)) + dG5) / am + 4 * om * N4, 'refaudit-01 l.83: 56.7'); assert bool(N35 <= arb('56.7'))
    N4s = put("N4s >= sup|W*''''| on (-5,5) off breaks, with N3, N35", N4of(N3.max(N35), H3))
    N4t = put("N4t: the same with the tight N3 (x in (b,1+2b))", N4of(N3, H3))
    # the strip term of coreT4: A_W[3] = 59.8 + XW 1e4, XW = 80 Eb
    XW = U(80 * Eb); put('coreT4 strip term XW*1e4 (assumed)', XW * arb('1e4')); put('strip term XW*N4 (proved)', XW * N4); put('A_W[3] proved: N3 + XW*N4', N3 + XW * N4, '<= 59.8 + 1.17e-27 used by coreT4')
    assert bool(N3 + XW * N4 <= arb('59.8')) and bool(H3 + XW * H4 <= arb('38.6'))
    # ------------------------------------------------------------------ p, Y, zeta^, phi (note 3.4): genuine sups up to order 3 (for the strips of p'', Y'', zeta^'')
    P0 = put('P0 >= sup|p*|', r.Pm + Ep + 2 * om * sup_abs(p.der())); L1p = put('L1p >= int|p*|', l1p(p).min(r.P1) + Ep + om * 2 * P0)
    P1 = put("P1 >= sup|p*'| off breaks", (H1 + 2 * L1h * P0 + P0 / am) / am, 'coreT4 A_p[1] = 48.71')
    P2 = put("P2 >= sup|p*''|", (H2 + L1h * P1 + H1 / am ** 2 + L1p * H2 + P1 / am) / am, 'coreT4 A_p[2] = 381.4')
    P3 = put("P3 >= sup|p*'''|", (H3 + L1h * P2 + P0 / am ** 2 * H1 + H2 / am ** 2 + L1p * H3 + H1 / am ** 2 * P0 + P2 / am) / am)
    Y0 = put('Y0 >= sup|Y*| on [b,1.2]', B['Ym'] + EYa + 2 * om * sup_abs(Ye.der())); STY1 = U(2 * Y0 * L1h + Y0 / am)
    Y1 = put("Y1 >= sup|Y*'| off breaks", (N1 * (1 + L1p) + 2 * wb * P0 + STY1) / am, 'coreT4 A_Y[1] = 84.14')
    STY2 = U(2 * Y0 * L1h2 + H1 * Y0 + Y1 / am); WP2 = U(N2 * L1p + J1 * P0 + 2 * wb * P1)
    Y2 = put("Y2 >= sup|Y*''|", (N2 + WP2 + STY2) / am, 'coreT4 A_Y[2] = 739.4')
    J2 = put("J2 >= sum of |jumps of W*''| in (-1.32,1.32)", 2 * (N2 + wb * H1 / am + 2 * w1 / am ** 2)); L1h3 = U((1 - 2 * ab + 2 * Eb) * H3)
    WP3 = U(N3 * L1p + J2 * P0 + J1 * P1 + 2 * wb * P2); STY3 = U(2 * Y0 * L1h3 + 2 * (H2 + H1 / am ** 2) * Y0 + H1 * Y1 + Y2 / am)
    Y3 = put("Y3 >= sup|Y*'''|", (N3 + WP3 + STY3) / am)
    put("Z1 >= sup|zeta^*'| on (0,1.2)", N1 * L1p + 2 * wb * P0 + STY1); put("Z2 >= sup|zeta^*''|", WP2 + STY2, 'coreT4 A_zeta[2] = 463'); put("Z3 >= sup|zeta^*'''|", WP3 + STY3)
    put("F2 >= sup|phi*''| off {0,+-(1-b)}", L1h * H1 + H1 / am, 'coreT4 A_phi[2] = 17.2'); put("F3 >= sup|phi*'''|", L1h * H2 + H2 / am, 'coreT4 A_phi[3] = 54.5')
    # ------------------------------------------------------------------ control (NUMERICAL): third/fourth derivatives of the approximants themselves
    print('--- control (NUMERICAL): the approximants\' own third and fourth derivatives')
    for nm, F, k, lo_, hi_ in (("h~'''", h, 3, None, None), ("h~''''", h, 4, None, None), ("W~''' [b,1+2b]", W5, 3, bq, cut), ("W~'''' [b,1+2b]", W5, 4, bq, cut), ("W~''' [1,5]", W5, 3, one, None), ("W~'''' [1,5]", W5, 4, one, None),
                               ("p~'''", p, 3, None, None), ("Y~'''", Ye, 3, None, None)):
        G = F
        for _ in range(k): G = G.der()
        v = sup_abs(G, lo_, hi_); out['control sup|%s|' % nm] = '%.6g' % float(v); print('  sup|%s| = %.6g' % (nm, float(v)), flush=True)
    dh = max(float(abs(Gh.at(q) / a - h2.der().at(q)).upper()) for q in (fmpq(1, 5), fmpq(3, 10), fmpq(1, 2), fmpq(3, 4)))
    W3 = W2.der(); dw = max(float(abs(-GW.at(q) / a - W3.at(q)).upper()) for q in (fmpq(1, 5), fmpq(2, 5), fmpq(3, 4), fmpq(9, 10), fmpq(11, 10), fmpq(13, 10)))
    print('  identity check: |G_h/a - h~\'\'\'| <= %.1e, |G_W/a - W~\'\'\'| <= %.1e at sample points' % (dh, dw)); out['identity check'] = [dh, dw]; assert dh < 1e-20 and dw < 1e-20
    out['time'] = time.time() - t0; json.dump(out, open(OUTL + 'wfour.json', 'w'), indent=1); print('done %.1f s -> data/loose5/wfour.json' % (time.time() - t0))

if __name__ == '__main__':
    main()
