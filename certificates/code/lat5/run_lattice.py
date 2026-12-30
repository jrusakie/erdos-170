# Erdos Problem 170, certificate package.  Piece lat5: Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""lat5/run_lattice.py -- driver of the exact lattice check of budA (2.1)-(2.4).   usage: run_lattice.py [free_rounds_per_grid=2 (each round = 54 classes)] [full_seeds_per_grid=8]
Writes data/lat5/lattice.txt and lattice.json (nothing else).  Every zero reported is an exact zero of Q (== 0 on fmpq), no float enters a decision."""
import sys, os, json, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cmp_expchk import *

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); OUT = os.path.join(ROOT, 'data', 'lat5')
LOG = open(os.path.join(OUT, 'lattice.txt'), 'w'); RES = {}; FAIL = []
def pr(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
def must(ok, what):
    if not ok: FAIL.append(what); pr('   *** UNEXPECTED:', what)
fl = lambda v: '%.3g' % float(v)

MK = {'signed': 'signed', 'pos': 'pos', 'delta': 'delta', 'mix': ('signed', 'delta', 'pos')}


def check(I_, full=False):
    """all identities on one instance: returns {name: exact residual}"""
    T = core_groups(I_); R = regrouped(I_); E = sum((T[g] for g in CORE13), Z0); r = {}
    r['(2.4)'] = E - assemble(I_, R)
    for g, v in group_map(I_, T, R).items(): r['map ' + g] = v
    a, b = pointwise(I_); r['(2.1) pointwise'], r['(2.3) pointwise'] = a, b
    for g, v in f_paired(I_, R).items(): r['F-paired ' + g] = v
    ov = one_variable(I_)
    for g in ('A1', 'B0', 'B3', 'KK'): r['one-variable ' + g] = R[g] - ov[g]
    if full: r['one-variable Main (3.1)'] = R['Main'] - ov['Main']
    if I_.s0 is not None:
        v, df = eq62(I_); r['(6.2)'] = v - R['Pos'] - I_.ap * R['<MLf,omega>']; r['kernel 1.3(a)'] = df
        r['Prop 7.1 exact part'] = eq71(I_) - R['Q+J2']
    X = None
    if full and I_.kind == 'full':
        X = rest_groups(I_)
        r['J = int D~ + |e|'] = X['J'] - I_.Dt.total() - I_.e.total()
        r['E_total = (2.4) + gap + exc + |e|^2/2m'] = X['E_total'] - (assemble(I_, R) + X['Gmain'] + X['GD'] + X['Gg'] + X['e'] + X['J2 cross'] + X['J2 ee'])
    return r, T, R, X, E


# ------------------------------------------------------------------------------------------------ 0. bookkeeping matrix
def bookkeeping():
    """symbolic: image of every core group as {atom: {power of alpha': coefficient}} (auxiliary atoms: cPh = <c_P,h>, th = beta0<tau,h>, tp = beta0<tau,p>);
    the sum must be (2.4), i.e. auxiliary atoms cancel and every regrouped term has exactly its coefficient, once."""
    img = {'TW': {('Main', 0): 1, ('cPh', 0): 1}, 'KK': {('KK', 0): 1}, 'P1': {('cPu', 0): 1, ('cPh', 0): -1},
           'b0': {('tu', 1): 1, ('th', 1): -1, ('tp', 2): -1}, 'psi': {('PSI_A', 1): 1, ('PSI_B', 1): 1}, 'ell': {('ELL', 0): 1}, 'LS': {('LS', 0): 1},
           'A1': {('A1', 1): 1, ('th', 1): 1}, 'B': {('B0', 2): 1, ('tp', 2): 1, ('B3', 3): 1},
           'Lrho': {('<MLf,omega>', 1): 1, ('<MLf,rho_r>', 1): 1, ('LR2', 2): 1}, 'KYD': {("KYD'", 2): 1}, 'Q': {('Q', 0): 1}, 'J2c': {('J2c', 0): 1}}
    want = {('Main', 0): 1, ('KK', 0): 1, ('LS', 0): 1, ('ELL', 0): 1, ('Q', 0): 1, ('J2c', 0): 1, ('cPu', 0): 1, ('tu', 1): 1, ('<MLf,omega>', 1): 1, ('A1', 1): 1,
            ('PSI_B', 1): 1, ('PSI_A', 1): 1, ('<MLf,rho_r>', 1): 1, ('B0', 2): 1, ('B3', 3): 1, ('LR2', 2): 1, ("KYD'", 2): 1}
    tot = {}
    for g in img:
        for a, c in img[g].items(): tot[a] = tot.get(a, 0) + c
    tot = {a: c for a, c in tot.items() if c}
    assert sorted(img) == sorted(CORE13) and len(set(CORE13)) == 13
    return tot == want


def stat(v, st):
    for g, x in v.items():
        a = abs(float(x)); s_ = st.setdefault(g, [a, a, 0]); s_[0] = min(s_[0], a); s_[1] = max(s_[1], a); s_[2] += (x == 0)


def run():
    t0 = time.time(); nf = int(sys.argv[1]) if len(sys.argv) > 1 else 2; ng = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    pr('== 0. bookkeeping: images of the 13 groups sum to (2.4), auxiliary terms cancel, every coefficient once:', bookkeeping()); must(bookkeeping(), 'bookkeeping')
    # ------------------------------------------------------------------------------------------- A. free instances
    pr('\n== A. free instances (only the p-equation, sum k = 1 and evenness of k, M hold; alpha\' unrelated to a1 - a0)')
    cnt = {}; bad = {}; st = {}; stE = []; combos = {}; terms = {}
    CLS = [(kk, nco, mk, sg_) for kk in ('signed', 'eta', 'delta') for nco, mk in ((1, 'signed'), (1, 'pos'), (1, 'delta'), (3, 'mix'), (3, 'signed'), (3, 'pos')) for sg_ in (1, -1, 'zero')]
    for gi, grid in enumerate(GRIDS):
        for s in range(nf * len(CLS) if grid[0] <= 30 else len(CLS) // 2):
            kk, nco, mk, sgn = CLS[s % len(CLS) if grid[0] <= 30 else (2 * s + gi) % len(CLS)]
            I_ = free_instance(10000 * gi + s, grid, ncomp=nco, kkind=kk, Mkind=MK[mk], apsign=sgn, solve='hp'[s % 5 == 4], geom=((s + s // len(CLS)) % 2 == 0))
            r, T, R, _, E = check(I_)
            key = ('%d comp' % nco, kk, mk, 'ap>0' if I_.ap > 0 else ('ap<0' if I_.ap < 0 else 'ap=0')); combos[key] = combos.get(key, 0) + 1
            for g, v in r.items():
                cnt[g] = cnt.get(g, 0) + 1
                if v != 0: bad.setdefault(g, []).append((grid, s))
            stE.append(abs(float(E))); stat(T, st); stat({g: coeff(I_)[g] * R[g] for g in coeff(I_)}, terms)
            if s % 4 == 0 and grid[0] <= 30:
                df, _, _ = compare(I_, to_expchk(I_)); cnt['expchk groups (13)'] = cnt.get('expchk groups (13)', 0) + 1
                if any(v != 0 for v in df.values()): bad.setdefault('expchk groups (13)', []).append((grid, s))
    N = len(stE)
    pr('instances: %d; |E_core| from %.3g to %.3g' % (N, min(stE), max(stE)))
    for g in cnt: pr('   %-32s exactly 0 on %4d / %4d' % (g, cnt[g] - len(bad.get(g, [])), cnt[g])); must(not bad.get(g), 'free ' + g)
    pr('   distinct (mixture, k, M, sign) classes: %d; alpha\'>0: %d, <0: %d, =0: %d; k = delta_0: %d; M = delta_0: %d; both: %d; mixtures: %d' % (
        len(combos), sum(v for c, v in combos.items() if c[3] == 'ap>0'), sum(v for c, v in combos.items() if c[3] == 'ap<0'), sum(v for c, v in combos.items() if c[3] == 'ap=0'),
        sum(v for c, v in combos.items() if c[1] == 'delta'), sum(v for c, v in combos.items() if c[2] == 'delta'), sum(v for c, v in combos.items() if c[1] == 'delta' and c[2] == 'delta'), sum(v for c, v in combos.items() if c[0] != '1 comp')))
    pr('   size of the groups (min, max of |value| over the instances, number of exact zeros):'); pr('     ' + '; '.join('%s %.2g..%.2g (%d)' % (g, *st[g]) for g in CORE13))
    pr('   size of the terms of (2.4) with their coefficients:'); pr('     ' + '; '.join('%s %.2g..%.2g (%d)' % (g, *terms[g]) for g in terms))
    RES['A'] = dict(instances=N, checked=cnt, nonzero={g: len(v) for g, v in bad.items()}, classes={str(k): v for k, v in combos.items()}, group_sizes=st, term_sizes=terms)
    # ------------------------------------------------------------------------------------------- B. full instances
    pr('\n== B. full instances (all reference facts exact at once: p-equation, sum p = -1, F = 1 on [b,1+2dl+c), F(0) = 1, H1, Y-equation; mu1 = a1 eta + tau with G, e)')
    cnt = {}; bad = {}; tE = []; info = []; vz = {}; nV0 = 0
    for gi, grid in enumerate(GRIDS):
        for s in range(ng if grid[0] < 37 else (3 if grid[0] < 50 else 1)):
            kk = ('eta', 'eta', 'delta')[s % 3]; mk = ('signed', 'mix', 'delta', 'pos')[s % 4]
            if s == ng - 1 or (grid[0] >= 37 and s == 2): kk, mk = 'delta', 'delta'
            I_ = full_instance(5000 + 100 * gi + s, grid, ncomp=3 if mk == 'mix' else 1, kkind=kk, Mkind=MK[mk], apsign=(1, -1)[(s // 2 + gi) % 2], geom=True, beta0='zeta' if s % 4 != 3 else 'free')
            fc = facts(I_); must(all(v == 0 for v in fc.values()), 'facts %s %d' % (grid, s))
            r, T, R, X, E = check(I_, full=True); tE.append(abs(float(X['E_total'])))
            info.append((grid, kk, mk, 1 if I_.ap > 0 else -1, float(I_.gam), float(I_.e.total())))
            for g, v in r.items():
                cnt[g] = cnt.get(g, 0) + 1
                if v != 0: bad.setdefault(g, []).append((grid, s))
            if grid[0] <= 25:
                df, _, _ = compare(I_, to_expchk(I_)); g = 'expchk groups (13 + Gmain, GD, Gg, e, J2, E_total)'; cnt[g] = cnt.get(g, 0) + 1
                if any(v != 0 for v in df.values()): bad.setdefault(g, []).append((grid, s))
            if kk == 'delta' and mk == 'delta':                          # V = 0: core-01 1.4 / budA 5.2(a)
                nV0 += 1; P = prim(I_); reg = I_._reg; z = {g: R[g] for g in ('Main', 'KK', 'LS', 'ELL', 'Pos', '<MLf,omega>', 'A1', 'PSI_A', 'PSI_B', '<MLf,rho_r>')}
                pop = mcorr(P.pm, P.pm); V_ = sum(((P.pm.get(x, Z0) + pop.get(x, Z0)) * I_.W(x) for x in range(I_.ib, I_.n + 1)), Z0)      # V~ = <w, p + p o p> on [b,inf)
                z['B0 + V~'] = R['B0'] + V_; z['B3 - <Y,p+pop>'] = R['B3'] - pair(I_.Y, P.pm) - pair(I_.Y, pop)
                z['E_core - (Q+J2) - al^2[B0 + al B3 + LR2 + KYD\']'] = E - R['Q+J2'] - I_.ap ** 2 * (R['B0'] + I_.ap * R['B3'] + R['LR2'] + R["KYD'"])
                for g, v in z.items():
                    if v != 0: vz.setdefault(g, []).append((grid, s, fl(v)))
    N = len(tE); pr('instances: %d; |E_total| from %.3g to %.3g; alpha\'>0: %d, <0: %d; gamma in [%.3g, %.3g], |e| in [%.3g, %.3g]' % (
        N, min(tE), max(tE), sum(i[3] > 0 for i in info), sum(i[3] < 0 for i in info), min(i[4] for i in info), max(i[4] for i in info), min(i[5] for i in info), max(i[5] for i in info)))
    for g in cnt: pr('   %-60s exactly 0 on %3d / %3d' % (g, cnt[g] - len(bad.get(g, [])), cnt[g])); must(not bad.get(g), 'full ' + g)
    pr('   V = 0 (k = delta_0, M = delta_0; eta a point mass anywhere in [0,c)): %d instances; Main, KK, LS, ELL, Pos, <MLf,omega>, A1, PSI_A, PSI_B, <MLf,rho_r>, B0 + V~, B3 - <Y,p+p o p>, and' % nV0)
    pr('     E_core = (Q+J2) + alpha\'^2 [B0 + alpha\' B3 + LR2 + KYD\'] all exactly 0:', not vz, vz if vz else ''); must(not vz, 'V=0 formulas')
    RES['B'] = dict(instances=N, checked=cnt, nonzero={g: len(v) for g, v in bad.items()}, V0=nV0)
    # ------------------------------------------------------------------------------------------- C. expchk's own references
    pr('\n== C. expchk\'s own stress references (full_instance of code/expchk/model.py; the p-equation is FALSE there)')
    ok = okp = 0; rows = []
    CS = [(25, s, 1 + 2 * (s % 2)) for s in range(8)] + [(40, 0, 1), (50, 0, 1), (50, 1, 3)]
    for n, s, c in CS:
        E_ = EX.full_instance(n, s, ncomp=c); I_ = from_expchk(E_); df, T, X = compare(I_, E_); R = regrouped(I_); reg = I_._reg; P = prim(I_)
        res = sum((T[g] for g in CORE13), Z0) - assemble(I_, R)
        pred = I_.ap * sum((P.MLf(x) * (reg['X'](x) + reg['Shp'](x)) * I_.d for x in range(I_.ib, I_.n + 2 * I_.nd + 2)), Z0)
        ok += all(v == 0 for v in df.values()); okp += (res == pred and res != 0); rows.append((n, s, c, fl(res)))
    pr('   groups equal expchk\'s (12 named core groups, (int D~)^2/2m, Gmain, GD, Gg, e, J2, E_total): %d / %d instances' % (ok, len(CS)))
    pr('   (2.4) residual = alpha\' int_{x>=b} MLf (X + S_h p) exactly and nonzero: %d / %d; residuals %s' % (okp, len(CS), rows))
    must(ok == len(CS) and okp == len(CS), 'expchk references'); RES['C'] = dict(instances=len(CS), equal=ok, defect_formula=okp, rows=rows)
    controls(); single_terms(); physical()
    pr('\nUNEXPECTED RESULTS: %d %s' % (len(FAIL), FAIL if FAIL else '')); pr('time %.1f s' % (time.time() - t0))
    RES['unexpected'] = FAIL; RES['time'] = time.time() - t0
    json.dump(RES, open(os.path.join(OUT, 'lattice.json'), 'w'), indent=1)


# ------------------------------------------------------------------------------------------------ D. hypotheses: one at a time
def controls():
    pr('\n== D. hypothesis controls (each row: 3 instances; "0" = exactly zero).  regr = residual of (2.4); the other columns: which identities fail')
    base = [dict(seed=11, grid=(25, 6, 4, 1)), dict(seed=12, grid=(22, 7, 3, 2)), dict(seed=13, grid=(20, 6, 2, 2))]
    F_ = lambda b, **k: free_instance(b['seed'], b['grid'], **{**dict(geom=True, apsign=1), **k})
    rows = []
    def row(name, mk, expect, ctl=(), full=False, watch=()):
        """expect: 'zero' / 'nonzero' for (2.4); watch: names of other identities that must fail (nonzero)"""
        out = []; fails = {}
        for b in base:
            I_ = mk(b); T = core_groups(I_); R = regrouped(I_, ctl); res = sum((T[g] for g in CORE13), Z0) - assemble(I_, R); out.append(res)
            r = {}
            for g, v in group_map(I_, T, R).items(): r['map ' + g] = v
            a, b_ = pointwise(I_); r['(2.1)'], r['(2.3)'] = a, b_
            for g, v in f_paired(I_, R).items(): r['F-paired ' + g] = v
            ov = one_variable(I_)
            for g in ('A1', 'B0', 'B3', 'KK') + (('Main',) if full else ()): r['1-var ' + g] = R[g] - ov[g]
            for g, v in r.items():
                if v != 0: fails[g] = fails.get(g, 0) + 1
        good = all(v == 0 for v in out) if expect == 'zero' else all(v != 0 for v in out)
        must(good, 'control ' + name)
        for w_ in watch: must(fails.get(w_, 0) == len(base), 'control %s: %s should fail' % (name, w_))
        pr('   %-62s (2.4): %-34s fails: %s' % (name, ', '.join('0' if v == 0 else fl(v) for v in out), ', '.join('%s' % g for g in fails) or '-'))
        rows.append(dict(name=name, expect=expect, residuals=[fl(v) if v != 0 else '0' for v in out], fails=fails))
    def pert_h(b, j, **k):
        I_ = F_(b, **k); h = dict(I_.h); h[j(I_)] += fmpq(1, 100); return I_.copy(h=h)
    def pert_k(b, **dk):
        I_ = F_(b); k = Meas(I_.k)
        for x, v in dk['add'].items(): k[x] = k.get(x, Z0) + v
        return I_.copy(k=k)
    pr('  -- (i) hypotheses that budA uses: broken one at a time -> nonzero')
    row('baseline (no alteration)', lambda b: F_(b), 'zero')
    row('p-equation broken: h(b+d) += 1/100', lambda b: pert_h(b, lambda I_: I_.ib + 1), 'nonzero', watch=['(2.3)', 'map Lrho'])
    row('p-equation broken: h(1) += 1/100', lambda b: pert_h(b, lambda I_: I_.n), 'nonzero', watch=['(2.3)', 'map Lrho'])
    row('sum k = 11/10', lambda b: pert_k(b, add={0: fmpq(1, 10)}), 'nonzero', watch=['(2.1)', '(2.3)', 'map psi', 'map Lrho'])
    row('k not even (k(1) += 1/20, k(-1) -= 1/20)', lambda b: pert_k(b, add={1: fmpq(1, 20), -1: -fmpq(1, 20)}), 'nonzero')
    row('u != h^ + D~: u(b) += d/10', lambda b: (lambda I_: I_.copy(um_override=prim(I_).um.plus(Meas({I_.ib: I_.d / 10}))))(F_(b)), 'nonzero', watch=['map b0'])
    row('M not even (int M kept)', lambda b: (lambda I_: I_.copy(comps=[(e_, M.plus(Meas({1: fmpq(1, 9), 0: -fmpq(1, 9)}))) for e_, M in I_.comps]))(F_(b)), 'nonzero', watch=['map KYD'])
    row('K != sum eta_i M_i*M_i (K(1), K(-1) += 1/50, K(0) -= 1/25)', lambda b: (lambda I_: I_.copy(K_override=prim(I_).K.plus(Meas({1: fmpq(1, 50), -1: fmpq(1, 50), 0: -fmpq(1, 25)}))))(F_(b)), 'nonzero', watch=['map KYD'])
    def avg(b):
        """mixture with total K, but couplings with the averaged filter M_bar = sum eta_i M_i"""
        I_ = F_(b, ncomp=3, Mkind=('signed', 'delta', 'pos')); Mb = Meas()
        for e_, M in I_.comps: Mb = Mb.plus(M, e_)
        return I_.copy(comps=[(ONE, Mb)], K_override=prim(I_).K)
    row('mixture K, couplings with the averaged filter', avg, 'nonzero', watch=['map KYD'])
    row('b - 2 delta <= 0 (filter sees x <= 0)', lambda b: free_instance(b['seed'], (b['grid'][0], 4, 2, 3), geom=True, apsign=1), 'nonzero', watch=['map psi', 'map Lrho'])
    row('int M = 2 ((int M)^2 != 1): (int D~)^2 != (int f~)^2', lambda b: F_(b, intM=fmpq(2)), 'nonzero', watch=['map Q+J2'])
    pr('  -- (ii) facts that (2.4) does not use: false -> still zero')
    row('int M = -1', lambda b: F_(b, intM=-ONE), 'zero')
    row('c + 2 delta > b, b - 2 delta > 0', lambda b: free_instance(b['seed'], (b['grid'][0], 6, 5, 2), geom=True, apsign=-1), 'zero')
    def oddW(b):
        I_ = F_(b); W0 = I_.W; return I_.copy(W=Fn(lambda x: W0(x) + (fmpq(1, 3) if x == I_.ib + 1 else Z0)))
    row('W not even', oddW, 'zero', ctl=('W odd ok',))
    def Y0(b, neg):
        I_ = F_(b); Yo = I_.Y; return I_.copy(Y=Fn(lambda x: Yo(x) + (fmpq(x + 7, 5) if (-3 if neg else 0) <= x < I_.ib else Z0)))
    row('Y != 0 on [0,b)', lambda b: Y0(b, False), 'zero'); row('Y != 0 on [-3d,b)', lambda b: Y0(b, True), 'zero')
    row('X_b := X_b + 1 (any constant)', lambda b: (lambda I_: I_.copy(Xb=I_.Xb + 1))(F_(b)), 'zero')
    row('beta0 := beta0 + 1 (any constant)', lambda b: (lambda I_: I_.copy(beta0=I_.beta0 + 1))(F_(b)), 'zero')
    row('alpha\' := alpha\' + 1/7 with a1 fixed (u, h^ rebuilt)', lambda b: (lambda I_: I_.copy(ap=I_.ap + fmpq(1, 7)))(F_(b)), 'zero')
    pr('      (H1, F = 1 on [b,inf), F(0) = 1, the Y-equation, sum p = -1, alpha\' = a1 + gamma - a0, m = |mu*|, Lam exponential, positivity are false in all of A already)')
    pr('  -- (iii) sign of one regrouped piece reversed -> nonzero')
    for c in ('psiB sign', 'X_b chi sign', 's~ sign', 'beta0<tau,h> sign', 'beta0<tau,p> sign'): row('reversed: ' + c, lambda b: F_(b), 'nonzero', ctl=(c,))
    # hypotheses of the one-variable forms, on full instances
    pr('  -- (iv) the one-variable forms (3.1), (5.1), (5.3), Prop 5.3 on full instances: facts removed one at a time (columns "fails")')
    basef = [dict(seed=21, grid=(16, 4, 2, 1)), dict(seed=22, grid=(20, 6, 2, 2)), dict(seed=23, grid=(22, 7, 3, 2))]
    base[:] = basef
    G_ = lambda b, **k: full_instance(b['seed'], b['grid'], **{**dict(apsign=1), **k})
    row('full baseline', lambda b: G_(b), 'zero', full=True)
    def pW(b, off):
        I_ = G_(b); W0 = I_.W; return I_.copy(W=Fn(lambda x: W0(x) + (fmpq(1, 50) if abs(x) == off(I_) else Z0)))
    row('F = 1 broken: W(+-(b+d)) += 1/50', lambda b: pW(b, lambda I_: I_.ib + 1), 'zero', full=True, watch=['1-var Main'])
    row('H1 broken: L(+-1) += d/50', lambda b: (lambda I_: I_.copy(L=I_.L.plus(Meas({I_.n: I_.d / 50, -I_.n: I_.d / 50}))))(G_(b)), 'zero', full=True, watch=['1-var Main'])
    row('W(+-(b-1d)) = 1/50 (W != 0 on (-b,b))', lambda b: pW(b, lambda I_: I_.ib - 1), 'zero', full=True, watch=['1-var Main', '1-var A1'])
    row('W(0) = 1/50 (KW(0) != 0)', lambda b: pW(b, lambda I_: 0), 'zero', full=True, watch=['1-var B0'])
    row('Y-equation broken: Y(b+d) += 1/50', lambda b: (lambda I_, : (lambda Yo: I_.copy(Y=Fn(lambda x: Yo(x) + (fmpq(1, 50) if x == I_.ib + 1 else Z0))))(I_.Y))(G_(b)), 'zero', full=True)
    row('K_total: int K = 4 (int M = 2)', lambda b: (lambda I_: I_.copy(comps=[(e_, M.scale(fmpq(2))) for e_, M in I_.comps]))(G_(b)), 'nonzero', full=True, watch=['map Q+J2'])
    row('c + 2 delta > b, b - 2 delta > 0', lambda b: (lambda I_: I_.copy(k=Meas({0: fmpq(1, 2), 5: fmpq(1, 4), -5: fmpq(1, 4)}), nc=6))(G_(b)), 'zero', full=True, watch=['1-var Main'])
    RES['D'] = rows


# ------------------------------------------------------------------------------------------------ E. every term dropped / doubled once
def single_terms():
    pr('\n== E. every group (left side) and every regrouped term (right side) dropped or doubled once: residual = -+ the term, must be nonzero')
    ins = [free_instance(31, (25, 6, 4, 1), geom=True, apsign=1), free_instance(32, (25, 6, 4, 1), ncomp=3, apsign=-1), full_instance(33, (20, 6, 2, 2), apsign=1), full_instance(34, (22, 7, 3, 2), ncomp=3, apsign=-1)]
    rows = {}
    for I_ in ins:
        T = core_groups(I_); R = regrouped(I_); c = coeff(I_); rhs = assemble(I_, R); lhs = sum((T[g] for g in CORE13), Z0); assert lhs == rhs
        for g in CORE13:
            for f_ in (0, 2):
                v = sum((T[x] * (f_ if x == g else 1) for x in CORE13), Z0) - rhs; must(v != 0, 'group %s x%d' % (g, f_)); rows.setdefault('group ' + g, []).append(fl(v))
        for g in c:
            for f_ in (0, 2):
                R2 = dict(R); R2[g] = R[g] * f_; v = lhs - assemble(I_, R2); must(v != 0, 'term %s x%d' % (g, f_)); rows.setdefault('term ' + g, []).append(fl(v))
    for g, v in rows.items(): pr('   %-20s residual (dropped, doubled) x 4 instances: %s' % (g, ', '.join(v)))
    RES['E'] = rows


# ------------------------------------------------------------------------------------------------ F. near-physical instances
def physical():
    pr('\n== F. near-physical exact references (float Newton, rounded, then every fact made exact): same residuals; the values against the certified continuum ones (NUMERICAL comparison)')
    rows = []
    for grid, V, apv, nco, V0 in (((25, 4, 2, 1), 1.6e-5, fmpq(1, 200), 1, False), ((50, 8, 2, 3), 1.6e-5, fmpq(1, 200), 1, False), ((50, 8, 2, 3), 1.6e-5, -fmpq(9, 2000), 3, False), ((50, 8, 2, 3), 0, fmpq(1, 200), 1, True)):
        I_ = physical_instance(77, grid, V, apv, ncomp=nco, V0=V0); fc = facts(I_); fc.pop('ap_rel')
        must(all(v == 0 for v in fc.values()), 'physical facts'); r, T, R, _, E = check(I_, full=True); must(all(v == 0 for v in r.values()), 'physical %s' % (grid,))
        P = prim(I_); mn = min(P.um.values()); mx = max(v / I_.d for v in P.um.values())
        h_ok = min(I_.h.values()) > -fmpq(1, 100); hyp = dict(u0=mn >= 0, u1=mx <= 1 / I_.a1, K=min(P.K.values()) >= 0, sig=min(I_.sa.values()) >= 0)
        q = dict(a0=float(I_.a0), beta0=float(I_.beta0), Yb=float(I_.Y(I_.ib)), wb=float(I_.W(I_.ib)), B0=float(R['B0']), B3=float(R['B3']), m=float(I_.m), E_core=float(E))
        if V: q.update({'Main/V': float(R['Main']) / V, 'A1/V': float(R['A1']) / V, 's2/V': float(sum((v * (x * I_.d) ** 2 for x, v in P.K.items()), Z0)) / V})
        rows.append(dict(grid=grid, V=V, ap=float(apv), ncomp=nco, residuals_nonzero=[g for g, v in r.items() if v != 0], hyp={k_: bool(v) for k_, v in hyp.items()}, values=q))
        pr('   n=%d V=%.2g alpha\'=%+.4f comps %d%s: nonzero residuals: %s of %d; u in [0,1/a1], K >= 0, sigma_a >= 0: %s' % (grid[0], V, float(apv), nco, ' (M = k = delta_0)' if V0 else '', [g for g, v in r.items() if v != 0], len(r), all(hyp.values())))
        pr('      ' + ', '.join('%s %.5g' % kv for kv in q.items()))
    pr('      certified continuum values: a0 .62660, beta0 3.85626, Y(b+) -5.89582, w(b) .16193, B0(V=0) 2.30177, B3(V=0) -12.7501, m 1.56102 (lattice values differ by O(d))')
    RES['F'] = rows


if __name__ == '__main__':
    run()
