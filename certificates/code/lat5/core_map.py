# Erdos Problem 170, certificate package.  Piece lat5: Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""lat5/core_map.py -- does code/core/assemble.py evaluate budA (8.2) as written, every term once?

M1  map: every term of (2.4)/(8.2) -> the line(s) of code/core/*.py that bound it; the quoted source lines are asserted to contain the expected text.
M2  the REAL source of assemble.py is executed with only its input constants replaced (line 35: the two JSON tables; lines 41-45: the literals) by independent random
    values; every term of evaluate() and the eight alpha'-coefficients handed to acost() are compared with an own transcription of budA (8.2) (arb, 200 bits).
M3  which constant enters which output (one at a time), M4 dropping or doubling any addend of the transcription is detected.
M5  ends of the balls: with wide balls for all inputs, tot(wide) <= the exact minimum of (8.2) at random points of the balls and random alpha'.
M6  the 360 stored pieces of data/core/assembly.json: beta_core = sum of the six terms; own pointwise (8.2) at both ends of every piece >= the stored bound.
M7  filter functionals of the Legendre shapes against an own quadrature (NUMERICAL): E|S|^j, t_KK, e1, |M|_1 and the leak functional, to exclude a factor 2.
M8  the inputs t_KK, e1/V, leak/V of the 360 pieces recomputed; M9 tabulated constants against the numbers printed in budA-01 (label check).
Reads code/core, data/core, data/filtA, data/main; writes only data/lat5/core_map.{txt,json}."""
import sys, os, json, re, random, hashlib, time
sys.path.append('code/refaudit')
import reductions as rb
sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); CORE = os.path.join(ROOT, 'code', 'core'); OUT5 = os.path.join(ROOT, 'data', 'lat5')
SRC = open(os.path.join(CORE, 'assemble.py')).read(); LINES = {f: open(os.path.join(CORE, f)).read().split('\n')[2:] for f in ('assemble.py', 'onevar.py', 'coupling.py', 'filters.py')}
LOG = open(os.path.join(OUT5, 'core_map.txt'), 'w'); RES = {}; FAIL = []
def pr(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
def must(ok, what):
    if not ok: FAIL.append(what); pr('   *** UNEXPECTED:', what)

# ------------------------------------------------------------------------------------------------ load the real module, inputs replaceable
JL = "OV = json.load(open(OUT + 'onevar.json')); CP = json.load(open(OUT + 'coupling.json'))"
LIT = LINES['assemble.py'][40:45]                                       # lines 41-45
LITNAMES = ['AQ', 'BQ', 'CTH', 'kap', 'l0', 'lam', 'cc', 'th', 'a1p', 'a1m', 'amp', 'amm', 'rc']


def load(patch=None, lits=None):
    """namespace of code/core/assemble.py; patch = (OV, CP) dictionaries, lits = dict of literal constants (None: as in the source)"""
    s = SRC
    if patch is not None:
        assert s.count(JL) == 1; s = s.replace(JL, 'OV, CP = _PATCH')
    if lits is not None:
        blk = '\n'.join(LIT); assert s.count(blk) == 1
        s = s.replace(blk, '\n'.join(['(%s) = _LITS' % ', '.join(LITNAMES)] + ['pass'] * 4))
    ns = {'__name__': 'core_assemble_lat5', '__file__': os.path.join(CORE, 'assemble.py'), '_PATCH': patch, '_LITS': [lits[k] for k in LITNAMES] if lits else None}
    exec(compile(s, 'code/core/assemble.py', 'exec'), ns); return ns


N0 = load(); arb, fmpq = N0['arb'], N0['fmpq']; from flint import arb_poly, ctx
OV0, CP0 = N0['OV'], N0['CP']
# keys of the two tables used by assemble.py and my short names for them
KEYS = {'beta': ('O', 'const beta'), 'beta0': ('O', 'const beta0'), 'Xb': ('O', 'const Xb'), 'wbb2': ('O', 'const wbbeta2'), 'Vt': ('O', 'const Vt'), 'b': ('O', 'const b'),
        'omFp-': ('O', 'const omF_pos_lo'), 'omFn-': ('O', 'const omF_neg_lo'), 'omFp+': ('O', 'const omF_pos_hi'), 'omFn+': ('O', 'const omF_neg_hi'),
        "Fp''min": ('O', "Fp'' min |s|<=.16"), "Fp''max": ('O', "Fp'' max |s|<=.16"), "Yphi''min": ('O', "Yphi'' min |s|<=.16"), "Yphi''max": ('O', "Yphi'' max |s|<=.16"),
        'Ysig-': ('O', 'Ysig/s^2 lower (0,.16]'), 'Ysig+': ('O', 'Ysig/s^2 upper (0,.16]'), 'Hc-': ('O', 'Hc/s^2 lower (0,.16]'), 'Hc+': ('O', 'Hc/s^2 upper (0,.16]'),
        'Pcr+': ('O', '(Pc-p(b+)s)/s^2 upper (0,.16]'), 'Ymax': ('O', 'max|Y| on [b,.2102]'),
        "Wp''+max": ('O', "Wp'' on (0,0.16] max"), "Wp''-max": ('O', "Wp'' on [-0.16,0) max"), "AXY''+min": ('O', "AXY'' on (0,0.16] min"), "AXY''-min": ('O', "AXY'' on [-0.16,0) min"),
        "Yp''+min": ('O', "Yp'' on (0,0.16] min"), "Yp''-min": ('O', "Yp'' on [-0.16,0) min"), "Yp''+max": ('O', "Yp'' on (0,0.16] max"), "Yp''-max": ('O', "Yp'' on [-0.16,0) max"),
        "Gs''+min": ('O', "Gs'' on (0,0.11] min"), "Gs''-min": ('O', "Gs'' on [-0.11,0) min"), "PP''+max": ('O', "PP'' on (0,0.11] max"), "PP''-max": ('O', "PP'' on [-0.11,0) max"),
        "Ypop''+min": ('O', "Ypop'' on (0,0.11] min"), "Ypop''-min": ('O', "Ypop'' on [-0.11,0) min"), "Ypop''+max": ('O', "Ypop'' on (0,0.11] max"), "Ypop''-max": ('O', "Ypop'' on [-0.11,0) max"),
        'B3(0)': ('O', '<Y,p+pop> (certified, transfer T2)'), 'JYp': ('O', "theory: Yp' jump = -Y(b+)p(b+)"), 'gh1': ('O', "gh1 = h'(b+) (upper end)"), 'gh2': ('O', 'gh2'),
        'gp0': ('O', 'gp0 = p(b+) (upper end)'), 'gp1': ('O', 'gp1'), 'hmax': ('O', 'hmax = max (h + 1553/250000 p) on [b,.2102]'), 'pmax': ('O', 'pmax = max p on [b,b+.11]'),
        'W21': ('O', 'W21 = max w on [b,.2102]'), 's1': ('O', "s1 = max (S_h p)' on [b-.11,b]"), 'z1': ('O', "z1 = max zeta^' on [b-.11,b]"),
        'H_ell': ('C', 'H*_ell = sup_u |H_u|_{L2(I)}'), 'H_A': ('C', "H*_A = sup_u |Z1''(.+u)/sqrt(Lam)|"), 'H_r': ('C', "H*_r = sup_u |sqrt(Lam) X''(.+u)|"),
        'P*': ('C', 'P* <= sum'), 'Y*': ('C', 'Y* <= sum'), 'Jw_ell': ('C', 'sum |J| w (ell)'), 'Jw_A': ('C', 'sum |J| w (psi_A)'), 'Jw_r': ('C', 'sum |J| w (rho_r)'),
        'c_eps': ('C', 'c_eps = (2/3)^(1/2) 2^(-1/4)'), 'I2': ('C', 'I2 (max over corners, upper end used)')}
GUARD = [('O', 'min p on [b,.37]'), ('O', "(S_h p)' on [b-.11,b] min"), ('O', "zeta^' on [b-.11,b] min")]
FILT = ['V', 's2V', 's4V', 'EA1', 'EA3V', 'tKK', 'e1V', 'M1sq', 'leakV']


def tables(vals):
    O, C = {}, {'ncell': 0}
    for nm, (t, k) in KEYS.items(): (O if t == 'O' else C)[k] = {'mid': vals[nm]}
    for t, k in GUARD: O[k] = {'mid': '1'}
    return O, C


# ------------------------------------------------------------------------------------------------ own transcription of budA (8.2)
def mine(c, f, skip=None, dbl=None):
    """budA Theorem 8.1 / (8.2), unnormalised, from the text of [budA-01] (Props 3.1-7.1), with the two changes declared in core-01 section 4: 1-F in A1 with
    the mean of the two sides, |M|_1^2 -> M1sq = sum eta_i |M_i|_1^2.  c: constants, f: filter functionals.  skip/dbl: name of an addend dropped/doubled (M4).
    Returns the al'-free terms and the coefficient lists [a^1..a^4] of P(+-a) - N(a)^2/(4 r')."""
    def g(nm, v): return arb(0) if nm == skip else (2 * v if nm == dbl else v)
    V = f['V']; s2, s4, EA1, EA3 = f['s2V'] * V, f['s4V'] * V, f['EA1'], f['EA3V'] * V; tKK, e1 = f['tKK'], f['e1V'] * V; cc, lam, kap, l0, be, b0 = c['cc'], c['lam'], c['kap'], c['l0'], c['beta'], c['beta0']
    a1p, a1m = c['a1p'], c['a1m']
    ET2 = s2 + 2 * V; ET3 = EA3 + 6 * V * EA1 + 2 * cc * V; ET4 = s4 + 12 * s2 * V + 2 * cc ** 2 * V                                                      # (R3)
    Main = g('Main A', V * c['AQ']) - g('Main B s2', V * c['BQ'] * s2) - g('Main B c^2/6', V * c['BQ'] * cc ** 2 / 6) - g('Main theta s2', c['wbb2'] * s2) - g('Main theta s4', c['wbb2'] * c['CTH'] * s4)   # (3.2)
    KK = -g('KK', a1p ** 2 * c['W21'] * tKK * V)                                                                                                       # Prop 3.2
    LS0 = -g('LS gh1', kap * be * l0 * c['gh1'] * ET3 / 12) - g('LS gh2', kap * be * l0 * c['gh2'] * ET4 / 24) - g('LS kk', kap * a1p ** 2 * l0 * c['hmax'] * tKK * V)          # (4.1)
    LSp = -g('LSp gp0', kap * be * l0 * c['gp0'] * ET2 / 4) - g('LSp gp1', kap * be * l0 * c['gp1'] * ET3 / 12)
    y5 = g('A1 y5', c['Ymax'] * a1p ** 2 * tKK * V)
    A1m = (g('A1 1-F', (c['omFp-'] + c['omFn-']) / 2 * ET2) + g("A1 Fp", c["Fp''min"] * V) - g("A1 Yphi", c["Yphi''max"] * V) + g('A1 Ysig', c['Ysig-'] * ET2 / 2) - y5 - g('A1 Hc', c['Hc+'] * b0 * ET2 / 2))   # (5.2)
    A1M = (g('A1 1-F', (c['omFp+'] + c['omFn+']) / 2 * ET2) + g("A1 Fp", c["Fp''max"] * V) - g("A1 Yphi", c["Yphi''min"] * V) + g('A1 Ysig', c['Ysig+'] * ET2 / 2) + y5 - g('A1 Hc', c['Hc-'] * b0 * ET2 / 2))
    PPmax = c["PP''+max"].max(c["PP''-max"])
    B0 = (g('B0 -V~', -c['Vt']) - g('B0 PP', PPmax / 4 * s2) - g('B0 Wp', (c["Wp''+max"] + c["Wp''-max"]) / 4 * ET2) + g('B0 AXY', (c["AXY''+min"] + c["AXY''-min"]) / 4 * ET2)
          + g('B0 Gs', (c["Gs''+min"] + c["Gs''-min"]) / 4 * s2) - g('B0 Pc', c['Pcr+'] * b0 * ET2 / 2))                                                    # (5.4)
    B3m = g('B3(0)', c['B3(0)']) + g('B3 Yp', (c["Yp''+min"] + c["Yp''-min"]) / 4 * ET2) + g('B3 Ypop', (c["Ypop''+min"] + c["Ypop''-min"]) / 4 * s2)              # Prop 5.3
    B3M = g('B3(0)', c['B3(0)']) + g('B3 jump', c['JYp'] * ET2.sqrt() / 2) + g('B3 Yp', (c["Yp''+max"] + c["Yp''-max"]) / 4 * ET2) + g('B3 Ypop', (c["Ypop''+max"] + c["Ypop''-max"]) / 4 * s2)
    z1 = c['z1']
    psi1 = -g('psi1 gh1', z1 * c['gh1'] * EA3 / 12) - g('psi1 gh2', z1 * c['gh2'] * s4 / 24); psi2 = -g('psi2 gp0', z1 * c['gp0'] * s2 / 4) - g('psi2 gp1', z1 * c['gp1'] * EA3 / 12)       # Prop 6.2(b)
    Pi = (g('Pi e1', b0 / a1m * e1) + g('Pi chi gh1', kap * c['Xb'] * l0 * c['gh1'] * ET2 / 4) + g('Pi chi gh2', kap * c['Xb'] * l0 * c['gh2'] * ET3 / 6)
          + g('Pi s~ gh1', kap * l0 * c['s1'] * c['gh1'] * EA3 / 12) + g('Pi s~ gh2', kap * l0 * c['s1'] * c['gh2'] * s4 / 24))                               # (6.1)
    v34 = V.sqrt() * V.sqrt().sqrt()                                                                                                                 # V^{3/4};  N = |M|_1 [...]: Props 6.1, 6.2(a), 6.4
    Ne = g('N_ell H', c['H_ell'] * V) + g('N_ell J', c['Jw_ell'] * c['c_eps'] * v34)
    NA = g('N_A H', c['H_A'] * V) + g('N_A J', c['Jw_A'] * c['c_eps'] * v34); Nr = g('N_r H', c['H_r'] * V) + g('N_r J', c['Jw_r'] * c['c_eps'] * v34); N2 = g('N_2 P*', c['P*']) + g('N_2 Y*', c['Y*'])
    fl = g('floor', a1p * lam ** 2 / 4 * (lam * cc / 2).cosh() * V); rp = c['rc'] - fl                                                                 # Prop 7.1
    N = arb_poly([Ne, NA + Nr, N2]); cost = N * N * (f['M1sq'] / (4 * rp))
    Pp = arb_poly([0, A1m + LSp + psi1, B0 + psi2, B3m])                                                                                             # al' = a >= 0
    Pm = arb_poly([0, -A1M - Pi - g('psi- 1/a1', z1 * s2 / 4 / a1m), B0 - g('psi- pmax', c['pmax'] * z1 * s2 / 4), -B3M])                             # al' = -a < 0
    up, um = Pp - cost, Pm - cost
    return dict(Main=Main, KK=KK, LS0=LS0, Leak=-g('Leak', f['leakV'] * V), ell=up[0], plus=[up[i] for i in range(1, 5)], minus=[um[i] for i in range(1, 5)], A1m=A1m, A1M=A1M, B0=B0, B3m=B3m, B3M=B3M, Pi=Pi, rp=rp)


ADDENDS = ['Main A', 'Main B s2', 'Main B c^2/6', 'Main theta s2', 'Main theta s4', 'KK', 'LS gh1', 'LS gh2', 'LS kk', 'LSp gp0', 'LSp gp1', 'A1 1-F', 'A1 Fp', 'A1 Yphi', 'A1 Ysig', 'A1 y5', 'A1 Hc',
           'B0 -V~', 'B0 PP', 'B0 Wp', 'B0 AXY', 'B0 Gs', 'B0 Pc', 'B3(0)', 'B3 Yp', 'B3 Ypop', 'B3 jump', 'psi1 gh1', 'psi1 gh2', 'psi2 gp0', 'psi2 gp1', 'Pi e1', 'Pi chi gh1', 'Pi chi gh2', 'Pi s~ gh1',
           'Pi s~ gh2', 'N_ell H', 'N_ell J', 'N_A H', 'N_A J', 'N_r H', 'N_r J', 'N_2 P*', 'N_2 Y*', 'floor', 'psi- 1/a1', 'psi- pmax', 'Leak']


def vec(m, V):
    """outputs in the code's normalisation: terms /V;  c1 /V, c2..c4 as they are"""
    o = {'main': m['Main'] / V, 'KK': m['KK'] / V, 'LS0': m['LS0'] / V, 'leak': m['Leak'] / V, 'ell': m['ell'] / V}
    for s, k in (('+', 'plus'), ('-', 'minus')):
        for i in range(4): o['c%d%s' % (i + 1, s)] = m[k][i] / V if i == 0 else m[k][i]
    return o


def run_code(ns, f):
    """evaluate() of the real source; the arguments of acost() are recorded"""
    rec = []; ac = ns['acost']
    def spy(c1, c2, c3, c4, amax, vhi):
        rec.append((c1, c2, c3, c4, amax, vhi)); return ac(c1, c2, c3, c4, amax, vhi)
    ns['acost'] = spy
    try:
        V = f['V']; sq = V.sqrt()
        T, tot, aux = ns['evaluate'](V, V.upper() if hasattr(V, 'upper') else V, sq, sq.sqrt(), f['s2V'], f['s4V'], f['EA1'], f['EA3V'], f['tKK'], f['e1V'], f['M1sq'], f['leakV'])
    finally: ns['acost'] = ac
    o = {k: arb(T[k]) for k in ('main', 'KK', 'LS0', 'leak', 'ell')}
    for s, r in zip('+-', rec):
        for i in range(4): o['c%d%s' % (i + 1, s)] = arb(r[i])
    assert len(rec) == 2 and rec[0][4] is ns['amp'] and rec[1][4] is ns['amm']
    return o, T, tot, aux


def same(a, b, tol=1e-35):
    d = a - b; s = abs(a).upper() + abs(b).upper() + arb('1e-40'); return bool(abs(d).upper() < s * arb(tol))


R = random.Random(20261226)
def rq(lo, hi): return fmpq(R.randint(round(lo * 10 ** 9), round(hi * 10 ** 9)), 10 ** 9)
def actual(nm):
    t, k = KEYS[nm]; return arb((OV0 if t == 'O' else CP0)[k]['mid']).mid()
LIT0 = {k: arb(N0[k]) for k in LITNAMES}
def rand_const(width=.3):
    """independent random factors on every constant"""
    vals = {nm: float(actual(nm)) * (1 + width * (2 * R.random() - 1)) for nm in KEYS}
    vals['b'] = .1601971; vals = {k: '%.17g' % v for k, v in vals.items()}
    lits = {k: arb(fmpq(round(float(v) * (1 + width * (2 * R.random() - 1)) * 10 ** 12), 10 ** 12)) for k, v in LIT0.items()}
    return vals, lits
def rand_filter():
    V = arb(rq(.01, 1.6)) * arb('1e-5')
    f = dict(V=V, s2V=arb(rq(9, 13)), EA1=arb(rq(.2, 1)) * (V * 12).sqrt(), tKK=arb(rq(0, .1)), e1V=arb(rq(0, 2)), M1sq=arb(rq(1, 1.3)), leakV=arb(rq(0, .1)))
    f['s4V'] = arb(rq(300, 2500)) * V; f['EA3V'] = arb(rq(20, 60)) * V.sqrt(); return f
def consts(vals, lits): return {**{k: arb(v) for k, v in vals.items()}, **lits}


# ================================================================================================ M1 the map
MAP = [  # regrouped term of (2.4) | budA | form in (8.2) | (file, line, regex) ...
 ('Main', 'Prop 3.1 (3.2)', 'Main-', [('assemble.py', 102, r"T\['main'\] = AQ - BQ \* \(s2 \+ cc \*\* 2 / 6\) - wbb2 \* \(s2V \+ CTH \* s4V\)")]),
 ('KK', 'Prop 3.2', 'KK-', [('assemble.py', 103, r"T\['KK'\] = -a1p \*\* 2 \* W21 \* tKK")]),
 ('LS', 'Prop 4.1 (4.1)', "LS0- + al'_+ LSp", [('assemble.py', 104, r"T\['LS0'\] = -kap \* beta \* l0 \* \(gh1 \* ET3V / 12 \+ gh2 \* ET4V / 24\) - kap \* a1p \*\* 2 \* l0 \* hmax \* tKK"), ('assemble.py', 106, r"LSp = -kap \* beta \* l0 \* \(gp0 \* ET2V / 4 \+ gp1 \* ET3V / 12\)"), ('assemble.py', 124, r"A1lo \+ LSp \+ psi1 \+ x1")]),
 ('ELL', 'Prop 6.1', 'N_ell', [('assemble.py', 85, r"nJ_ell = sJw_ell \* ceps"), ('assemble.py', 117, r"nell = Hell \* sqV \+ nJ_ell \* qV"), ('assemble.py', 119, r"T\['ell'\] = -M1sq \* nell \*\* 2 / \(4 \* rp\)")]),
 ('Q + J2', 'Prop 7.1 (7.1) + (C)', '(r_c - fl)|F|^2 - Leak', [('assemble.py', 84, r"fl_coef = a1p \* lam \*\* 2 / 4 \* \(lam \* cc / 2\)\.cosh\(\)"), ('assemble.py', 105, r"T\['leak'\] = -leakV"), ('assemble.py', 116, r"rp = rc - fl_coef \* Vb"), ('assemble.py', 171, r"leakV = a1p \* I2 \* arb\(qf\(sc\)\) / arb\(vlo\)"), ('assemble.py', 192, r"leak_bot = .* \* resc \* FB_SAFETY")]),
 ("Pos + al'<MLf,omega>", 'Prop 6.3 (6.1)', "0 (al' >= 0); -|al'| Pi (al' < 0)", [('assemble.py', 86, r"xstar = \(amm \* U\(beta0\) / omFp_lo\)\.sqrt\(\)"), ('assemble.py', 115, r"Pi = beta0 / a1m \* e1V \+ kap \* Xb \* l0 \* \(gh1 \* ET2V / 4 \+ gh2 \* ET3V / 6\) \+ kap \* l0 \* s1 \* \(gh1 \* EA3V / 12 \+ gh2 \* s4V / 24\)"), ('assemble.py', 125, r"-A1hi - Pi - ")]),
 ("al' A1", 'Prop 5.1 (5.2)', "al' A1- / |al'|(-A1+)", [('assemble.py', 78, r"kA_lo = \(omFp_lo \+ omFn_lo\) / 2 \+ YSIGlo / 2 - beta0 \* HChi / 2"), ('assemble.py', 79, r"kA_hi = \(omFp_hi \+ omFn_hi\) / 2 \+ YSIGhi / 2 - beta0 \* HClo / 2"), ('assemble.py', 107, r"y5 = Ymax \* a1p \*\* 2 \* tKK"), ('assemble.py', 108, r"A1lo = kA_lo \* ET2V \+ \(FPPmin - YPHImax\) - y5"), ('assemble.py', 109, r"A1hi = kA_hi \* ET2V \+ \(FPPmax - YPHImin\) \+ y5")]),
 ("al' PSI_B", 'Prop 6.2(b)', "psi1, psi2 / -(1/a1- + a pmax) z1 s2/4", [('assemble.py', 113, r"psi1 = -z1 \* \(gh1 \* EA3V / 12 \+ gh2 \* s4V / 24\)"), ('assemble.py', 114, r"psi2 = -z1 \* \(gp0 \* s2 / 4 \+ gp1 \* EA3 / 12\)"), ('assemble.py', 124, r"B0lo \+ psi2 \+ x2"), ('assemble.py', 125, r"- z1 \* s2V / \(4 \* a1m\) \+ x1, B0lo - pmax \* z1 \* s2 / 4 \+ x2")]),
 ("al' PSI_A", 'Prop 6.2(a)', "|al'| N_A", [('assemble.py', 85, r"nH_A = HA \+ Hr; nJ_A = \(sJw_A \+ sJw_r\) \* ceps"), ('assemble.py', 118, r"nA = nH_A \* sqV \+ nJ_A \* qV")]),
 ("al'<MLf,rho_r>", 'Prop 6.4', "|al'| N_r", [('assemble.py', 85, r"nH_A = HA \+ Hr; nJ_A = \(sJw_A \+ sJw_r\) \* ceps"), ('assemble.py', 118, r"nA = nH_A \* sqV \+ nJ_A \* qV")]),
 ("al'^2 B0", 'Prop 5.2 (5.4)', "al'^2 B0-", [('assemble.py', 80, r"kB_ET2 = -\(Wp_pmax \+ Wp_mmax\) / 4 \+ \(AXY_pmin \+ AXY_mmin\) / 4 - beta0 \* PCRhi / 2"), ('assemble.py', 81, r"kB_s2 = -PPmax / 4 \+ \(Gs_pmin \+ Gs_mmin\) / 4"), ('assemble.py', 110, r"B0lo = -Vt \+ kB_ET2 \* ET2 \+ kB_s2 \* s2")]),
 ("al'^3 B3", 'Prop 5.3', "a^3 B3- / -a^3 B3+", [('assemble.py', 82, r"kB3lo_ET2, kB3lo_s2 = \(Yp_pmin \+ Yp_mmin\) / 4, \(Ypop_pmin \+ Ypop_mmin\) / 4"), ('assemble.py', 83, r"kB3hi_ET2, kB3hi_s2 = \(Yp_pmax \+ Yp_mmax\) / 4, \(Ypop_pmax \+ Ypop_mmax\) / 4"), ('assemble.py', 111, r"B3lo = YPP \+ kB3lo_ET2 \* ET2 \+ kB3lo_s2 \* s2"), ('assemble.py', 112, r"B3hi = YPP \+ JYP \* ssqrt\(ET2\) / 2 \+ kB3hi_ET2 \* ET2 \+ kB3hi_s2 \* s2"), ('assemble.py', 124, r"B3lo \+ x3, c4, amp"), ('assemble.py', 125, r"-B3hi \+ x3, c4, amm")]),
 ("al'^2 (LR2 + KYD')", 'Prop 6.4', "al'^2 N_2", [('assemble.py', 85, r"n2 = Pst \+ Yst"), ('assemble.py', 123, r"c4 = -M1sq \* n2 \*\* 2 / \(4 \* rp\)")]),
 ('N(al\')^2/(4(r_c - fl))', 'Thm 8.1', 'Young step, cross terms', [('assemble.py', 120, r"x1 = -M1sq \* nell \* nA / \(2 \* rp\)"), ('assemble.py', 121, r"x2 = -M1sq \* \(Vb \* nA \*\* 2 \+ 2 \* sqV \* nell \* n2\) / \(4 \* rp\)"), ('assemble.py', 122, r"x3 = -M1sq \* sqV \* nA \* n2 / \(2 \* rp\)")]),
 ('sum', '(8.2)', 'total', [('assemble.py', 126, r"T\['alpha'\] = -arb\(cp\.max\(cm\)\)"), ('assemble.py', 127, r"tot = L\(T\['main'\]\) \+ L\(T\['KK'\]\) \+ L\(T\['LS0'\]\) \+ L\(T\['leak'\]\) \+ L\(T\['ell'\]\) \+ L\(T\['alpha'\]\)")]),
]
FUNCS = [('onevar.py', 25, r"Fh = corr\(We, h"), ('onevar.py', 27, r"F\['Fp'\] = corr\(p, Fh"), ('onevar.py', 28, r"F\['Yphi'\] = corr\(phie, Ye"), ('onevar.py', 29, r"F\['Ysig'\] = corr\(sig, Ye"), ('onevar.py', 30, r"F\['Wp'\] = corr\(We, p"),
         ('onevar.py', 31, r"F\['AXY'\] = corr\(X, Ye"), ('onevar.py', 32, r"F\['Gs'\] = corr\(Shp, Ye"), ('onevar.py', 33, r"F\['PP'\] = corr\(pope, We"), ('onevar.py', 34, r"F\['Yp'\] = corr\(p, Ye"), ('onevar.py', 35, r"F\['Ypop'\] = corr\(pope, Ye"),
         ('onevar.py', 81, r"Hc = antider\(restrict_to\(h"), ('onevar.py', 83, r"Pc = antider\(restrict_to\(p"),
         ('coupling.py', 89, r"Fh2 = restrict_to\(d2\(Fh\)"), ('coupling.py', 90, r"P2 = restrict_to\(d2\(c\.phie\)"), ('coupling.py', 91, r"Z2 = restrict_to\(d2\(restrict_to\(c\.zF, b"), ('coupling.py', 92, r"X2 = restrict_to\(d2\(c\.Shp\)\.scale\(-1\), b, one\)"),
         ('coupling.py', 102, r"mul\(Z2, Z2\), -LAM_"), ('coupling.py', 104, r"mul\(X2, X2\), LAM_"), ('coupling.py', 110, r"mul\(c\.p, c\.p\), LAM_"), ('coupling.py', 111, r"mul\(pop, pop\), LAM_"), ('coupling.py', 112, r"mul\(Ye, Ye\), -LAM_"), ('coupling.py', 113, r"mul\(SpY, SpY\), -LAM_"),
         ('coupling.py', 128, r"J_A = \[\(b, .*\(2 \* b, wb \* pb.*\(one - b"), ('coupling.py', 130, r"J_r = \[\(b, Xpb.*\(one - b, pb / a0"), ('coupling.py', 133, r"sJw_ell = abs\(J_ell\) \* w_inv\(one - b\)")]


def m1():
    pr('== M1. map of (2.4)/(8.2) to code/core (line numbers without the two header lines)')
    n = 0
    for term, prop, form, locs in MAP:
        for f, ln, rx in locs: ok = re.search(rx, LINES[f][ln - 1]) is not None; must(ok, 'map %s %s:%d' % (term, f, ln)); n += 1
        pr('   %-24s | %-22s | %-38s | %s' % (term, prop, form, ', '.join('%s:%d' % (f, ln) for f, ln, _ in locs)))
    for f, ln, rx in FUNCS: must(re.search(rx, LINES[f][ln - 1]) is not None, 'func %s:%d' % (f, ln)); n += 1
    pr('   source lines asserted: %d (of them %d definitions of one-variable functions, weights and kinks)' % (n, len(FUNCS)))
    # every name assigned in evaluate() is used, and each coefficient enters acost once
    RES['M1'] = dict(lines=n, terms=len(MAP))


def m2(ntab=40, nf=10):
    bad = {}; cnt = 0; worst = 0.0
    for t in range(ntab):
        vals, lits = rand_const(); ns = load(tables(vals), lits); c = consts(vals, lits)
        for _ in range(nf):
            f = rand_filter(); o, T, tot, aux = run_code(ns, f); m = vec(mine(c, f), f['V'])
            for k in m:
                cnt += 1
                if not same(o[k], m[k]): bad[k] = bad.get(k, 0) + 1
                worst = max(worst, float((abs(o[k] - m[k]).upper() / (abs(m[k]).upper() + arb('1e-40'))).mid()))
            six = sum((T[k].lower() for k in ('main', 'KK', 'LS0', 'leak', 'ell', 'alpha')), arb(0)); must(same(arb(tot), six), 'total is the sum of the six terms')
            for a, b_ in ((aux['A1lo'], 'A1m'), (aux['A1hi'], 'A1M')): must(same(arb(a), mine(c, f)[b_] / f['V']), 'aux ' + b_)
            for a, b_ in ((aux['B0lo'], 'B0'), (aux['B3lo'], 'B3m'), (aux['B3hi'], 'B3M'), (aux['rp'], 'rp')): must(same(arb(a), mine(c, f)[b_]), 'aux ' + b_)
            must(same(arb(aux['Pi']), mine(c, f)['Pi'] / f['V']), 'aux Pi')
    # the literals of the source are the interface values
    want = dict(AQ='2.1528', BQ='22.6', CTH='2.7', kap='1.3', l0='.055', lam='4', cc='.05', th='.95', a1p='.630288', a1m='.621922', amp='.006212', amm='.004679', rc='.0158')
    lit_ok = all(same(LIT0[k], arb(v)) for k, v in want.items()); must(lit_ok, 'literals')
    pr('== M2. real source of evaluate() with all %d constants and %d filter functionals random: %d comparisons (13 outputs: main, KK, LS0, leak, ell, c1..c4 for both signs), mismatches: %s; largest relative |difference| %.1e' % (len(KEYS) + len(LITNAMES), len(FILT), cnt, bad or 0, worst))
    pr('   literals of the source = round2-spec/ref2 values: %s' % lit_ok); must(not bad, 'M2'); RES['M2'] = dict(comparisons=cnt, mismatches=bad, worst=worst)


def m3():
    vals, lits = rand_const(.1); f = rand_filter(); base, _, _, _ = run_code(load(tables(vals), lits), f); dep = {}
    for nm in list(KEYS) + LITNAMES:
        v2, l2 = dict(vals), dict(lits)
        if nm in KEYS: v2[nm] = '%.17g' % (float(vals[nm]) * 1.0625)
        else: l2[nm] = lits[nm] * arb('1.0625')
        try: o, _, _, _ = run_code(load(tables(v2), l2), f)
        except AssertionError: dep[nm] = ['assert']; continue
        dep[nm] = [k for k in o if not same(o[k], base[k])]
    for nm in FILT:
        f2 = dict(f); f2[nm] = f[nm] * arb('1.0625'); o, _, _, _ = run_code(load(tables(vals), lits), f2); dep['[' + nm + ']'] = [k for k in o if not same(o[k], base[k])]
    pr('== M3. outputs changed by each input (one at a time):')
    inv = {}
    for nm, d in dep.items(): inv.setdefault(' '.join(d) or '(none of the 13 outputs)', []).append(nm)
    for d, nm in inv.items(): pr('   %-60s <- %s' % (d, ', '.join(nm)))
    RES['M3'] = dep


def m4():
    vals, lits = rand_const(.1); f = rand_filter(); f['tKK'] = arb('.05'); o, _, _, _ = run_code(load(tables(vals), lits), f); c = consts(vals, lits); miss = []; rows = {}
    for a in ADDENDS:
        for mode in ('skip', 'dbl'):
            m = vec(mine(c, f, **{mode: a}), f['V']); d = [k for k in m if not same(o[k], m[k])]
            if not d: miss.append((a, mode))
            rows[a + ' ' + mode] = d
    pr('== M4. each of the %d addends of (8.2) dropped or doubled in the transcription: %d of %d alterations detected; undetected: %s' % (len(ADDENDS), 2 * len(ADDENDS) - len(miss), 2 * len(ADDENDS), miss or 'none'))
    must(not miss, 'M4'); RES['M4'] = dict(addends=len(ADDENDS), undetected=miss, where=rows)


def m5(ntab=25, npt=40):
    """wide balls -> the code's lower bound against exact values of (8.2) at random points and random alpha' (including the ends)"""
    viol = 0; n = 0; mn = None
    for t in range(ntab):
        w = R.choice((.0005, .002, .01)); ctr = {nm: float(actual(nm)) for nm in KEYS}
        vals = {nm: '[%.17g +/- %.3g]' % (v, abs(v) * w) for nm, v in ctr.items()}; vals['b'] = '%.17g' % ctr['b']
        ns = load(tables(vals)); f0 = rand_filter(); V0 = f0['V']; rad = {k: float(f0[k].mid()) * w for k in FILT}
        fw = {k: f0[k].mid() + arb(0, 1) * arb(rad[k] * 1.0000001) for k in FILT}
        vhi = fw['V'].upper(); sq = fw['V'].sqrt()
        T, tot, aux = ns['evaluate'](fw['V'], vhi, sq, sq.sqrt(), *[fw[k] for k in FILT[1:]])
        for _ in range(npt):
            e = lambda: R.choice((-1., 1., 2 * R.random() - 1))
            c = {nm: arb(ctr[nm]) * (1 + arb(w * .999999) * arb(e())) for nm in KEYS}; c['b'] = arb(ctr['b']); c.update(LIT0)
            f = {k: arb(float(f0[k].mid())) + arb(rad[k]) * arb(e()) for k in FILT}; m = mine(c, f); s = R.choice(('plus', 'minus')); amax = LIT0['amp'] if s == 'plus' else LIT0['amm']
            a = amax * arb(R.choice((0., 1., R.random(), .05 * R.random())))
            val = (m['Main'] + m['KK'] + m['LS0'] + m['Leak'] + m['ell'] + sum((m[s][i] * a ** (i + 1) for i in range(4)), arb(0))) / f['V']
            n += 1; d = float((val - tot).lower().mid()); mn = d if mn is None else min(mn, d)
            if not (val.lower() >= tot): viol += 1
    pr('== M5. ends of the balls: %d random points (constants, filter functionals, V, alpha\' inside wide balls): code bound > exact value of (8.2) in %d cases; smallest slack %.2e' % (n, viol, mn)); must(viol == 0, 'M5')
    RES['M5'] = dict(points=n, violations=viol, min_slack=mn)


def m6():
    A = json.load(open(os.path.join(ROOT, 'data/core/assembly.json'))); F = json.load(open(os.path.join(ROOT, 'data/core/filters.json')))
    fr = lambda s: fmpq(*map(int, s.split('/'))) if '/' in s else fmpq(int(s))
    c = {nm: arb((OV0 if KEYS[nm][0] == 'O' else CP0)[KEYS[nm][1]]['mid']) for nm in KEYS}; c.update(LIT0); six = ('main/V', 'KK/V', 'LS0/V', 'leak/V', 'ell/V', 'alpha/V')
    bs = 0.0; viol = 0; gap = 0.0; n = 0; mnslack = 1e9; fB = {r['c']: r for r in F['filtB']}; th = LIT0['th']
    for p in A['pieces']:
        bs = max(bs, abs(p['beta_core'] - sum(p[k] for k in six)))
        for vv in (p['vlo'], p['vhi']):
            V = arb(vv)
            if p['shape'].startswith('filtB'):
                r = fB[p['c']]; s2V = arb(p['p2_hi']) / th; s4V = arb(r['m4_upper']) / th ** 2 * V; f = dict(V=V, s2V=s2V, s4V=s4V, EA1=(s2V * V).sqrt(), EA3V=(s2V * s4V).sqrt(), M1sq=arb(p['M1sq']))
            else:
                L_ = F['legendre'][p['shape']]; cs = arb(fr(L_['c'])); f = dict(V=V, s2V=arb(fr(L_['p2_exact'])) / th, s4V=arb(fr(L_['C4_exact'])) * V, EA1=cs / th.sqrt() * arb(fr(L_['EU1_exact'])) * V.sqrt(),
                         EA3V=cs ** 3 / th ** fmpq(3, 2) * arb(fr(L_['EU3_exact'])) * V.sqrt(), M1sq=arb(fr(L_['M1_upper'])) ** 2)
            f.update(tKK=arb(p['tKK']), e1V=arb(p['e1V']), leakV=arb(p['leakV'])); m = mine(c, f)
            best = None
            for s, amax in (('plus', LIT0['amp']), ('minus', LIT0['amm'])):
                for i in list(range(0, 41)) + [.02, .05, .1, .2, .3, .5, .7]:
                    a = amax * arb(i) / 40; v = sum((m[s][j] * a ** (j + 1) for j in range(4)), arb(0)); v = float(v.mid()); best = v if best is None else min(best, v)
            val = float(((m['Main'] + m['KK'] + m['LS0'] + m['Leak'] + m['ell']) / V).mid()) + best / vv; n += 1; sl = val - p['beta_core']; mnslack = min(mnslack, sl); gap = max(gap, sl)
            viol += sl < 0
    pr('== M6. %d stored pieces: beta_core - (sum of the six stored terms) at most %.1e; own pointwise (8.2) at both ends of every piece (%d values): below the stored bound %d times; slack %.2e .. %.2e' % (len(A['pieces']), bs, n, viol, mnslack, gap))
    must(viol == 0 and bs < 1e-12 and len(A['pieces']) == 360, 'M6'); m0 = min(A['pieces'], key=lambda p: p['beta_core']); pr('   stored minimum: %.6f (%s, V in [%.4g, %.4g])' % (m0['beta_core'], m0['shape'], m0['vlo'], m0['vhi']))
    v0 = A['V0']; n2 = c['P*'] + c['Y*']; pl = -c['Vt'] + c['amp'] * c['B3(0)'] - c['amp'] ** 2 * n2 ** 2 / (4 * c['rc']); mi = -c['Vt'] - c['amm'] ** 2 * n2 ** 2 / (4 * c['rc'])
    pr('   V = 0 brackets: own %.6f, %.6f; stored %.6f, %.6f' % (float(pl.mid()), float(mi.mid()), v0['bracket_plus_min'], v0['bracket_minus_min'])); must(abs(float(pl.mid()) - v0['bracket_plus_min']) < 1e-9 and abs(float(mi.mid()) - v0['bracket_minus_min']) < 1e-9, 'V0')
    RES['M6'] = dict(pieces=len(A['pieces']), sum_defect=bs, values=n, below=viol, slack=[mnslack, gap])


def m7():
    import numpy as np
    from numpy.polynomial import legendre as Lg
    F = json.load(open(os.path.join(ROOT, 'data/core/filters.json'))); pr('== M7. filter functionals of the Legendre shapes, own Gauss-Legendre quadrature (NUMERICAL) against the values used by core, at delta = .055'); out = {}
    b, cc, th = .1601971605, .05, .95; x, w = rb.f.nodes(400)
    for name, fn, c, cf, _ in N0['LEGENDRE']:
        m = np.load(os.path.join(ROOT, fn)); m = m / (2 * m[0]); co = np.zeros(2 * len(m)); co[::2] = m; M = lambda t: np.where(abs(t) <= 1, Lg.legval(np.clip(t, -1, 1), co), 0.)
        def K(u):                                                                     # (M*M)(u), exact support [u-1,1]
            u = abs(np.atleast_1d(u)); h_ = (2 - u) / 2; s = (u / 2)[:, None] + h_[:, None] * x[None, :]; return rb.rows(M(s) * M(u[:, None] - s) * w[None, :]) * h_
        u = 1 + x; wu = w; Ku = K(u); mom = lambda j: 2 * float(rb.total(rb.power(u, j) * Ku * wu)); L_ = F['legendre'][name]; cs = float(fmpq(c)) if not isinstance(c, float) else c
        d = .055; Vt = th * (d / cs) ** 2; lo = (b - 2 * cc) / d; uu = lo + (2 - lo) * (1 + x) / 2; tK = 2 * float(rb.total(K(uu) / (b - d * uu) ** 2 * w) * (2 - lo) / 2) if lo < 2 else 0.
        s0 = L_['s0_used']; lo = s0 / d; uu = lo + (2 - lo) * (1 + x) / 2; e1 = float(rb.total(K(uu) * (d * uu - s0) * w) * (2 - lo) / 2)
        xs = np.linspace(-1, 1, 200001); M1 = float(rb.total(np.diff(xs)*(abs(M(xs))[:-1]+abs(M(xs))[1:])/2))
        C = json.load(open(os.path.join(ROOT, 'data/filtA', cf)))['leak'][-1]; V2, V1 = C['V2'], C['V1']; rr = []
        for V in (V1, (V1 * V2) ** .5, V2):                                           # L(V) = sup_{z >= c} (cos^2 sqrt(th) - cos_+^2(sqrt(th) z/c)) |M0^(z + i lam delta/2)|^2
            dl = cs * (V / th) ** .5; z = np.linspace(cs, cs + 160, 16001); ex = rb.exp(-2 * dl * x)[None, :] * rb.cos(z[:, None] * x[None, :]); ey = rb.exp(-2 * dl * x)[None, :] * rb.sin(z[:, None] * x[None, :]); mv = (M(x) * w)[None, :]
            mh = rb.rows(ex * mv) ** 2 + rb.rows(ey * mv) ** 2; ph = th ** .5 * z / cs; rr.append(float(((rb.cos(th ** .5) ** 2 - np.where(ph < np.pi / 2, rb.cos(ph) ** 2, 0.)) * mh).max()))
        row = {'E|U|': (mom(1), L_['EU1']), 'E|U|^3': (mom(3), L_['EU3']), 'EU^4': (mom(4), L_['EU4']), 'p2': (cs ** 2 * mom(2), L_['p2']), 't_KK': (tK, L_['tKK_at_delta055']), 'e1/V': (e1 / Vt, L_['e1_over_V_at_delta055']), '|M|_1': (M1, L_['M1']), 'leak sup L': (max(rr), C['sup_cert'])}
        out[name] = {k: v for k, v in row.items()}; pr('   %-5s ' % name + '; '.join('%s %.6g / %.6g' % (k, *v) for k, v in row.items()))
        for k, (a, b_) in row.items(): must((a <= b_ * (1 + 1e-6) if k in ('t_KK', '|M|_1', 'leak sup L') else abs(a - b_) < 1e-6 * abs(b_)) and a > .9 * b_, 'M7 %s %s' % (name, k))
    RES['M7'] = out


def m8():
    """the inputs t_KK, e1/V and leak/V stored for the 360 pieces, recomputed: own quadrature (Legendre shapes, NUMERICAL), Markov constants and the leak records of filtA / filtB"""
    import numpy as np
    from numpy.polynomial import legendre as Lg
    A = json.load(open(os.path.join(ROOT, 'data/core/assembly.json')))['pieces']; F = json.load(open(os.path.join(ROOT, 'data/core/filters.json'))); fr = lambda s: fmpq(*map(int, s.split('/'))) if '/' in s else fmpq(int(s))
    x, w = rb.f.nodes(200); b = float(actual('b')); th = .95; a1I2 = .630288 * float(actual('I2')); out = {}; n = 0
    def put(k, stored, own, up): r = stored / own - 1; o = out.setdefault(k, [r, r, 0]); o[0] = min(o[0], r); o[1] = max(o[1], r); o[2] += 1; must(-1e-9 <= r <= up, 'M8 ' + k)
    for name, fn, c, cf, _ in N0['LEGENDRE']:
        m = np.load(os.path.join(ROOT, fn)); m = m / (2 * m[0]); co = np.zeros(2 * len(m)); co[::2] = m; cs = float(c); s0 = F['legendre'][name]['s0_used']; leak = json.load(open(os.path.join(ROOT, 'data/filtA', cf)))['leak']
        def K(u):
            h_ = (2 - u) / 2; s = (u / 2)[:, None] + h_[:, None] * x[None, :]; return rb.rows(Lg.legval(s, co) * Lg.legval(np.clip(u[:, None] - s, -1, 1), co) * w[None, :]) * h_
        for p in (q for q in A if q['shape'] == name):
            d = p['delta_hi']; must(abs(d - cs * (p['vhi'] / th) ** .5) < 1e-9 * d, 'M8 delta'); n += 1
            lo = (b - .1) / d
            if lo < 2: u = lo + (2 - lo) * (1 + x) / 2; put('t_KK Legendre', p['tKK'], 2 * float(rb.total(K(u) / (b - d * u) ** 2 * w) * (2 - lo) / 2), .12)
            else: must(p['tKK'] == 0, 'M8 tKK=0')
            lo = s0 / d
            if lo < 2: u = lo + (2 - lo) * (1 + x) / 2; e = float(rb.total(K(u) * (d * u - s0) * w) * (2 - lo) / 2) / p['vlo']; (put('e1/V Legendre', p['e1V'], e, 1e-6) if e > 1e-9 else must(p['e1V'] < 2e-9, 'M8 e1 tiny'))
            else: must(p['e1V'] == 0, 'M8 e1=0')
            mid = (p['vlo'] * p['vhi']) ** .5; sub = [r for r in leak if r['V1'] <= mid <= r['V2']]; must(len(sub) >= 1 and all(r['V1'] <= p['vlo'] * (1 + 1e-14) and p['vhi'] <= r['V2'] * (1 + 1e-14) for r in sub[:1]), 'M8 leak subrange')
            put('leak/V Legendre', p['leakV'], a1I2 * sub[0]['sup_cert'] / p['vlo'], 1e-9)
    fB = {r['c']: r for r in F['filtB']}; s0 = F['legendre']['A']['s0_used']            # tolerance 2e-8, upwards only: core takes upper ends of arb balls, whose radii are rounded up to 30 bits
    for p in (q for q in A if q['shape'].startswith('filtB')):
        r = fB[p['c']]; s4 = r['m4_upper'] / th ** 2 * p['vhi'] ** 2; n += 1
        put('t_KK filtB (s4/((b-.11)^2(b-.1)^4))', p['tKK'], s4 / ((b - .11) ** 2 * (b - .1) ** 4), 2e-8)                   # P(|S| > b - .1) <= s4/(b-.1)^4, (b-|S|)^-2 <= (b-.11)^-2
        put('e1/V filtB (27 s4/(512 s0^3))', p['e1V'], .5 * max((y - 1) / y ** 4 for y in np.linspace(1.3, 1.4, 20001)) / s0 ** 3 * s4 / p['vhi'], 1e-6)     # E(S-s0)_+ <= (1/2) max_y (y-1)/y^4 s0^-3 E S^4
        put('leak/V filtB (1.01 x filtB record)', p['leakV'], 1.01 * r['leakV_bottom_filtB'] * r['Vbot_float'] * a1I2 / (.6303 * .8829) / p['vlo'], 2e-8)
    pr('== M8. inputs of the %d stored pieces recomputed, stored/own - 1:' % n); [pr('   %-38s %4d values, %.2e .. %.2e' % (k, v[2], v[0], v[1])) for k, v in out.items()]; RES['M8'] = out


BUDA = {'beta': 1.91897059, 'beta0': 3.85625689, 'Xb': 3.31027199, 'wbb2': .15537, 'Vt': -2.30176508, 'omFp-': 3.9537, 'omFn-': 3.8181, 'omFp+': 4.1796, 'omFn+': 3.9317, "Fp''min": -14.13, "Fp''max": -6.68, "Yphi''min": 3.65, "Yphi''max": 11.75,
        'Ysig-': -5.70, 'Ysig+': -4.05, 'Hc-': 1.531, 'Hc+': 1.636, 'Pcr+': -9.48, 'Ymax': 5.8959, 'B3(0)': -12.7501, 'JYp': 31.1471, 'gh1': 3.0626, 'gh2': 16.5, 'gp0': 5.2830, 'pmax': 5.2830, 'W21': .27005, 's1': 8.83, 'z1': 9.16,
        'H_ell': 13.63, 'H_A': 101.66, 'H_r': 23.11, 'P*': 2.455, 'Y*': 17.03, 'Jw_ell': .2584 * 1.351, 'Jw_A': 59.01, 'Jw_r': 12.05, 'c_eps': .68658, 'I2': .8832}
def m9():
    d = {k: float(actual(k)) / v - 1 for k, v in BUDA.items()}; big = {k: '%.6g vs %.6g' % (float(actual(k)), BUDA[k]) for k, v in d.items() if abs(v) > 2e-3}
    pr('== M9. %d constants of the tables against the numbers printed in budA-01 (label check): all within 0.2%% except %s' % (len(d), big))
    must(set(big) <= {'P*', 'Y*', 'gh2', 'H_A', "Fp''min", "Yphi''max", "Yphi''min", 'Ysig-'}, 'M9 labels'); pairs = [('omFp-', 'omFp+'), ('omFn-', 'omFn+'), ("Fp''min", "Fp''max"), ("Yphi''min", "Yphi''max"), ('Ysig-', 'Ysig+'), ('Hc-', 'Hc+')] + [("%s''%s%s" % (g, s, 'min'), "%s''%s%s" % (g, s, 'max')) for g in ('Yp', 'Ypop') for s in '+-']
    ok = all(actual(a) < actual(b_) for a, b_ in pairs); must(ok, 'M9 order'); pr('   lower end < upper end for the %d pairs: %s' % (len(pairs), ok)); RES['M9'] = dict(rel=d, large=big)


if __name__ == '__main__':
    t0 = time.time(); m1(); m2(); m3(); m4(); m5(); m6(); m7(); m8(); m9()
    pr('UNEXPECTED: %d %s' % (len(FAIL), sorted(set(FAIL)) or '')); pr('time %.1f s' % (time.time() - t0)); RES['unexpected'] = FAIL
    json.dump(RES, open(os.path.join(OUT5, 'core_map.json'), 'w'), indent=1)
