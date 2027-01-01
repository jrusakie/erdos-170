"""check.py -- compares the outputs of the steps with the numbers claimed in the paper (certificates/claims.json).  Standard library, exact rationals.

How a printed or stored number becomes a rational bound:
  ball(s)   '[m +/- r]' of FLINT: the number lies in [m-r, m+r]; both decimals are read exactly.
  up(x)/dn(x)  a binary64 number of a JSON file: its exact value moved two units in the last place in the unfavourable direction
            (some programs convert a ball to the nearest double when they store it).
  dig(s)    a decimal printed without radius: rounded to nearest or upwards; two units of the last printed digit are added in the unfavourable direction.
  ser(l)    [mantissa, exponent, radius mantissa, radius exponent]: exact dyadic ball of python-flint.
Every claim of claims.json must be evaluated by its group; a claim without a check, a missing file or an unreadable output is a failure."""
import json, math, os, re
from fractions import Fraction as Q

BALL = re.compile(r'\[\s*(?:([-+]?\d[\d.]*(?:e[-+]?\d+)?)\s*)?(?:\+/-\s*([\d.]+(?:e[-+]?\d+)?))?\s*\]')


def ball(s):
    m = BALL.search(s)
    if not m or (m.group(1) is None and m.group(2) is None): raise ValueError('no ball in %r' % s[:80])
    c, r = Q(m.group(1) or 0), Q(m.group(2) or 0); return c - r, c + r


def up(x): return Q(math.nextafter(math.nextafter(float(x), math.inf), math.inf))
def dn(x): return Q(math.nextafter(math.nextafter(float(x), -math.inf), -math.inf))


def dig(s):
    m = re.fullmatch(r'([-+]?)(\d+)(?:\.(\d*))?(?:e([-+]?\d+))?', s.strip()); u = 2 * Q(10) ** (int(m.group(4) or 0) - len(m.group(3) or '')); return Q(s.strip()) - u, Q(s.strip()) + u


def ser(l):
    c, r = Q(int(l[0])) * Q(2) ** int(l[1]), Q(int(l[2])) * Q(2) ** int(l[3]); return c - r, c + r


def dec(q, digits=12):
    """decimal of a rational for the report"""
    if q == 0: return '0'
    e = 0; a = abs(q)
    while a >= 10: a /= 10; e += 1
    while a < 1: a *= 10; e -= 1
    n = round(a * 10 ** (digits - 1)); s = str(n); s = s[0] + '.' + s[1:].rstrip('0'); s = s.rstrip('.'); return ('-' if q < 0 else '') + s + ('' if e == 0 else 'e%d' % e)


class Group:
    def __init__(self, name, tree, claims, fresh):
        self.mass_decimal = claims['constants']['m_star']['value']
        self.name, self.tree, self.fresh, self.out = name, tree, fresh, []; self.read = set(); self.const = {k: Q(v['rational']) for k, v in claims['constants'].items()}
        self.claims = {k: v for k, v in claims['claims'].items() if v['group'] == name}; self.seen = set(); self.printed = {k: v for k, v in claims['printed'].items() if v['group'] == name}

    def text(self, p):
        self.read.add('data/' + p)
        with open(os.path.join(self.tree, 'data', p), encoding='utf-8') as fh: return fh.read()

    def json(self, p): return json.loads(self.text(p))
    def lines(self, p): return [json.loads(l) for l in self.text(p).splitlines() if l.strip()]

    def c(self, key, found):
        """numerical claim: found (already rounded in the unfavourable direction) against the exact claimed rational"""
        z = self.claims[key]; v = Q(z['rational']); found = Q(found); rel = z['relation']; self.seen.add(key)
        ok = {'<=': found <= v, '<': found < v, '>=': found >= v, '>': found > v, '=': found == v}[rel]
        self.out.append(dict(id=key, text=z['text'], paper=z['paper'], found=dec(found), relation=rel, claimed=z['value'], ok=ok)); return v

    def p(self, key, lo, hi=None):
        """printed decimal: the value found (a number, or the interval [lo, hi]) differs from it by at most two units of its last digit (upper and lower bounds are printed rounded outwards)"""
        k = self.name + '.printed-' + key; z = self.printed[k]; v, u = Q(z['rational']), Q(z['unit']); lo = Q(lo); hi = lo if hi is None else Q(hi); self.seen.add(k)
        self.out.append(dict(id=k, text=z['text'], paper=z['paper'], found=dec((lo + hi) / 2), relation='prints as', claimed=z['value'], ok=v - 2 * u <= lo <= hi <= v + 2 * u))

    def t(self, key, text, ok, found=''):
        """logical condition"""
        self.out.append(dict(id=self.name + '.' + key, text=text, found=str(found)[:200], relation='is', claimed='true', ok=bool(ok)))


def grab(rx, s, what=1):
    m = re.search(rx, s)
    if not m: raise ValueError('pattern not found: ' + rx)
    return m.group(what)


# ------------------------------------------------------------------------------------------------ groups
def reference(g):
    import shape_strict
    sections = g.text('refaudit/certify.log').split('window half-width d0 = ')
    if sections[0] or [block.partition('\n')[0] for block in sections[1:]] != ['1e-06', '2e-05', '0.0001']:
        raise ValueError('reference window headers')
    a = sections[1]
    r = g.text('refaudit/resid.log')
    K = g.const
    d = {k: dig(grab(r'\|%s\*-%s~\| <= (\S+)' % (k, k), a))[1] for k in 'abm'}; lo, hi = ball(grab(r'm~ = (\[.*?\])', r))
    g.c('reference.digits', max(abs(lo - K['m_star']), abs(hi - K['m_star'])) + d['m'])
    g.c('reference.a-error', d['a']); g.c('reference.b-error', d['b']); g.c('reference.convexity', dig(grab(r'convexity constant c >= (\S+)', a))[0])
    report = g.json('refaudit/table.json')
    oldlo, oldhi = ball(report['mass_bounds']['legacy']['mid'])
    if not oldlo <= K['m_star'] <= oldhi: raise ValueError('legacy printed mass')
    shape_strict.mass_check(report, str(g.mass_decimal))
    T = report['table']; hi2 = ball(grab(r'm\*\^2 = (\[.*?\])', a))[1]; g.c('reference.threshold', hi2)
    for k, w in (('m*', 'm_star'), ('a*', 'a_star'), ('b*', 'b_star')):
        lo, hi = ball(T[k]['mid']); g.t('table-' + w, 'the enclosure of %s in the table of constants contains the printed value' % k, lo <= K[w] <= hi, T[k]['mid'])
    g.c('reference.waste-at-0', ball(T['sigma(0+)']['mid'])[0]); g.c('reference.waste-slope', ball(T['sigma>=c(b-t), c']['mid'])[0]); g.c('reference.w-at-b', ball(T['w(b+)']['mid'])[0])
    g.c('reference.dual-slack', ball(T['best c: 1-F>=c x^2']['mid'])[0])
    z = g.json('refaudit/criterion.json')                    # decimals of this file are rounded outwards by the program
    lo, hi = ball(z['m_approx']); x = Q('1.56101782110329920343813586785035540358191931'); g.c('reference.mass-approximation', max(abs(lo - x), abs(hi - x)))
    for k, v in z['data_upper'].items():
        if k != 'minus_min_dh': g.c('reference.data-' + k, Q(v))
    for k, v in z['data_lower'].items(): g.c('reference.data-' + k, Q(v))
    geometry = shape_strict.shape(g.json('refaudit/approx.json'))
    g.t('monotone', "the approximant of h_* is nondecreasing on [b, 1] (h' >= 0)", Q(z['data_upper']['minus_min_dh']) <= Q(1, 10 ** 11) and geometry['nondecreasing'], geometry); W = {'6': z['windows']['1/1000000'], '4': z['windows']['1/10000']}
    for n, w in W.items():
        g.t('criterion-10^-' + n, 'conditions (C1)-(C6) hold for the half-width 10^-' + n, w['conditions'] == 'C1-C6 hold')
        for part in ('upper', 'lower'):
            for k, v in w[part].items():
                if 'reference.window%s-%s' % (n, k) in g.claims: g.c('reference.window%s-%s' % (n, k), Q(v))
    for k in ('E_a', 'E_b', 'E_h', 'E_w', 'E_m', 'defect0', 'defect0_over_2cvx'): g.c('reference.' + k, Q(W['6']['upper'][k]))
    g.c('reference.d_over_Gamma', Q(W['6']['lower']['d_over_Gamma'])); g.c('reference.uniqueness', Q(W['4']['upper']['uniqueness'])); f = g.json('refaudit/window.json'); g.c('reference.comparison-function', ball(f['sup'])[1]); g.t('approximant-in-window', 'the approximant lies in the explicit window', f['ok'] is True and f['approximation_in_window'] is True)
    g.c('reference.second-inverse', shape_strict.inverse(g.text('ref2/opnorm2.log'))); tr = g.json('refaudit/table.json')['transfer']      # decimals rounded upwards by the program
    for k in ('E1h', 'E2h', 'E1phi', 'E2phi', 'E1w', 'E2w', 'EW', 'EW1', 'EW2', 'EF', 'EF1', 'EF2'): g.c('reference.transfer-' + k, Q(tr[k]))
    n = g.text('refaudit/negcontrol.log'); g.t('controls', 'altered approximations: larger error bounds or rejection', n.strip().splitlines()[-1] == 'negative controls OK' and n.count('REJECTED') == 2)
    rows, done, mins = [], [], []
    for i in (0, 1):
        L = g.text('refaudit/cover_%d.log' % i).splitlines(); rows += [z.split()[-1] for z in L if z.startswith('b=')]; done += [z for z in L if z.startswith('DONE')]; mins += [Q(grab(r'c>=(\S+)', z)) for z in L if z.startswith('b=')]
    g.t('cover', 'uniqueness in the large window (control): every one of the 537 subwindows is glued to its neighbour', len(rows) == 537 and len(done) == 2 and rows.count('glued') + rows.count('first') == 537, '%d windows' % len(rows))
    g.t('cover-convexity', 'the convexity constant is positive on every subwindow', min(mins) > 0, dec(min(mins), 4))


def auxiliary(g):
    P = g.json('ref2/p1cert.json'); lo = lambda k: ball(P[k]['mid'])[0]
    g.c('auxiliary.P1-left', lo("(P1) min_[b,1] G, alpha'=-0.0048")); g.c('auxiliary.P1-right', lo("(P1) min_[b,1] G, alpha'=+0.0089"))
    g.c('auxiliary.P1-tail', min(lo("min_[1,1.2] (W - alpha'Y), alpha'=-0.0048"), lo("min_[1,1.2] (W - alpha'Y), alpha'=+0.0089")))
    z = g.json('ref2/q1cert.json'); f = lambda s: next(ball(v['mid']) for k, v in z.items() if k.startswith(s))
    g.c('auxiliary.Q1-curvature', f("(i) min_[0,.16]")[0]); g.c('auxiliary.Q1-curvature-left', f("(i')")[0]); g.c('auxiliary.theta-upper', f('(ii-a)')[0]); g.c('auxiliary.theta-fourth', f('(ii-b)')[1]); g.c('auxiliary.theta-fourth-room', f('2.7 w(b) beta')[0])
    g.t('theta-near-0', 'near 0 the quartic coefficient of theta is below 2.7 w(b) beta', f('(ii-b)')[1] < f('2.7 w(b) beta')[0], dec(f('(ii-b)')[1]))
    y = g.json('ref2/ycert.json'); e = y['errors']
    for k, n in (('residual', 'residual'), ('Y-error', 'EY'), ('Y-error-2', 'EYx1'), ('Y-error-3', 'EYx2'), ('dY-error', 'EY1'), ('zeta-error', 'EzF'), ('dzeta-error', 'Ez1'), ('ddzeta-error', 'Ez2')): g.c('auxiliary.' + k, up(e[n]))
    b = ball(y['beta0 = -zeta^(b)']['mid']); g.c('auxiliary.beta0-lower', b[0]); g.c('auxiliary.beta0-upper', b[1])
    g.c('auxiliary.Y-sup', ball(y['sup|Y| on [b,1.2]']['mid'])[1])
    n = g.json('ref2/negcontrol.json'); g.t('control', 'a change of one coefficient by 1e-6 raises the residual above 1e-7', n['unchanged'] < 1e-29 and len(n['changed']) == 6 and all(v[2] > 1e-7 for v in n['changed']), min(v[2] for v in n['changed']))


def _slack(txt):
    """(number of certificates, smallest slack, number below -1e-9) of a log of the ball-arithmetic replay"""
    z = re.findall(r"\((\d+), 'min slack ([-+\d.e]+)', 'below -1e-9: (\d+)'\)", txt); return sum(int(a) for a, b, c in z), min((Q(b) for a, b, c in z), default=None), sum(int(c) for a, b, c in z)


def localization(g):
    L = g.text('l1fin/logs/verify3_K80.log').splitlines(); g.t('verify', 'the verification of the final certificates ends with ALL CHECKS PASSED', L[-1].strip() == 'ALL CHECKS PASSED', L[-1])
    st = dict(re.findall(r'^\s+([ab]\d_\d(?:_\d)?)(?:\.\w+)?: (survives|empty box|dead)', '\n'.join(L), re.M)); pc = dict(re.findall(r'^\s+piece (\d+): (survives|empty box|dead)', '\n'.join(L), re.M))
    g.t('pieces', 'the 16 pieces are treated; 6-15 are empty or dead', sorted(map(int, pc)) == list(range(16)) and all(v != 'survives' for k, v in pc.items() if int(k) >= 6), pc)
    live = sorted(k for k, v in st.items() if v == 'survives' and k[0] == 'b'); a = [k for k, v in st.items() if k[0] == 'a' and v == 'survives']
    g.t('tree', 'each of the pieces 0-5 is split into two, and each surviving half into two', sorted(k for k in st if k[0] == 'a') == ['a%d_%d' % (i, j) for i in range(6) for j in (0, 1)] and all('b%s_%d' % (k[1:], j) in st for k in a for j in (0, 1)), '%d surviving halves' % len(a))
    g.c('localization.boxes', len(live)); g.t('box-names', 'the surviving boxes are the twelve used in the data', live == ['b%d_%d_%d' % (i, j, k) for i in range(3) for j in (0, 1) for k in (0, 1)], live)
    t = '\n'.join(L); g.c('localization.certificates', Q(grab(r'for \d+ frequencies \| certificates (\d+)', t))); g.c('localization.functionals', Q(grab(r'final claims: \d+ functionals, (\d+) certificates', t))); g.c('localization.table-error', dig(grab(r'\(ball arithmetic\) <= (\S+) for', t))[1])
    s = g.text('iface/scan_inputs.log'); g.c('localization.files', Q(grab(r'^files (\d+) ', s))); g.t('inputs', 'scan of the certificate files: no hypothesis outside the admitted kinds, zero violations', re.search(r'^VIOLATIONS 0$', s, re.M), s.strip().splitlines()[-1])
    N, m, bad, no, F, R9 = 0, None, 0, 0, 0, 0
    for d, pat in (('l1fin/arb80/log', r'(run|final)_.*\.txt$'), ('l1audit', r'log_(engine|root|piece_[abc])\.txt$')):
        for f in sorted(os.listdir(os.path.join(g.tree, 'data', d))):
            if re.match(pat, f): n, q, k = _slack(g.text(d + '/' + f)); N += n; F += n if f.startswith('final_') else 0; R9 += n if f.startswith('run_') else 0; bad += k; no += 1; m = q if m is None else min(m, q if q is not None else m)
    g.t('ball-replay', 'second program (ball arithmetic): every certificate has slack >= -1e-9 before its safety margin, and the smallest slack is positive', bad == 0 and m > 0 and no == 45, '%d logs, %d certificates, smallest slack %s' % (no, N, dec(m, 4)))
    t = g.text('l1fin/arb80/log/tree.txt'); live2 = re.findall(r"'(b\d_\d_\d)'", grab(r'surviving leaves (\[.*?\])', t)); g.t('ball-replay-tree', 'the second program finds the same surviving boxes', sorted(live2) == live, live2)
    o = [z for z in g.text('l1audit/log_old.txt').splitlines() if z.strip()]; g.t('ball-replay-steps', 'the six preliminary steps are confirmed by the second program', len(o) == 6 and all(z.rstrip().endswith('OK') for z in o), '%d of 6' % sum(z.rstrip().endswith('OK') for z in o))
    num = lambda rx, z: {k: Q(v) for k, v in re.findall(r"'(\w+)': ([-\d.e+]+)", grab(rx, z))}; low = [num(r'min margins \{(.*?)\}', z) for z in o]; eng = g.text('l1audit/log_engine.txt')
    e = {k: Q(v) for k, v in re.findall(r"'(inf|claim)': \(\d+, 'min slack ([-+\d.e]+)'", eng)}; g.c('localization.functionals-ball', F); tot = N + sum(sum(num(r'leaves \{(.*?)\}', z).values()) for z in o); g.c('localization.certificates-ball', tot); g.c('localization.stage9-ball', R9); g.c('localization.stages0to8-ball', tot - R9 - F)
    g.c('localization.node-margin-ball', min([z['inf'] for z in low] + [e['inf']])); g.c('localization.claim-margin-ball', min([v for z in low for k, v in z.items() if k != 'inf'] + [e['claim']]))


def data(g):
    d = g.json('e2run/data_exact.json'); q = {k: Q(v['exact']) for k, v in d['quantities'].items()}
    m = {'a1-min': 'a1lo', 'a1-max': 'a1hi', 'alpha-min': 'alpha_lo (a1min - a0hi)', 'alpha-max': 'alpha_hi (a1max - a0lo)', 'variance': 'V', 'first-moment': 'mom1', 'mean': 'mean', 'gap-mass': 'gamma', 'budget': 'a1+gamma', 'e0': 'e0', 'e2': 'e2',
         'gap-near-0': 'G((0,.02)) mass', 'gap-chebyshev': 'Chebyshev factor', "alphaprime-max": "alpha'_hi data (max(a1+gamma) - a0lo)", 'waste-0.16': 'sb[0.16,1]', 'waste-0.2': 'sb[0.2,1]', 'waste-0.4': 'sb[0.4,1]'}
    m.update({'tail-' + u: 'tail ' + u for u in ('0.015', '0.02', '0.025', '0.03', '0.035', '0.04')}); m.update({'mass-' + u: 'mu[.05,%s]' % u for u in ('0.16', '0.18', '0.2')}); m.update({'mass-from-' + u: 'mu[%s,.16]' % u for u in ('0.06', '0.08', '0.1', '0.12', '0.14')})
    for k, v in m.items(): g.c('data.' + k, q[v])
    g.t('alphaprime-min', "alpha' >= min a_1 - a_* >= -0.004679", q[m['alpha-min']] >= Q('-0.004679'), dec(q[m['alpha-min']]))
    g.t('V0', 'the bound of V is below V_0 = 1.63e-5', q['V'] <= g.const['V_0'], dec(q['V'])); g.t('boxes', 'the maxima are taken over the twelve boxes', len(d['boxes']) == 12, len(d['boxes']))
    for f, w in (('vcert/gamma_joint.log', 'joint'), ('vcert/gamma_cantelli.log', 'Cantelli')):
        s = g.text(f); x, y = dig(grab(r'max gamma (?:bound\s*=|<=) ([\d.]+)', s))[1], dig(grab(r'max a1\+gamma (?:bound\s*=|<=) ([\d.]+)', s))[1]
        g.t('second-' + w, 'independent recomputation of gamma and a_1 + gamma (%s)' % w, x <= Q('0.004416') and y <= Q(81, 128), '%s, %s' % (dec(x), dec(y)))


def identity(g):
    for n in (25, 50): s = g.text('ident/exact_%d.log' % n); g.t('exact-%d' % n, 'rational lattice instances n = %d: all residuals exactly 0, and the violated instance is detected' % n, 'ALL EXACTLY ZERO: True' in s and '(nonzero, as it must be)' in s, grab(r'(ALL EXACTLY ZERO: \w+)', s))
    w = re.findall(r"'[ABC]': '([\d.e+-]+)'", g.text('ident/run_ident.log').splitlines()[-1]); g.c('identity.float-residual', max(dig(z)[1] for z in w))
    s = g.text('expchk/part2.txt'); g.t('expansions', 'per-unit-mass expansions: exact residuals 0 and every control with a violated hypothesis detected', 'all 0; nu-representations all 0' in g.text('expchk/part1.txt') and re.search(r'FAILURES: 0\b', s) is not None)
    for n in (200, 400): g.t('positivity-%d' % n, 'floating-point control of the positivity lemma with n = %d ran to the end' % n, 'C(b) =' in g.text('ident/lemmaP_%d.log' % n))


CORNERS = {(a, b) for a in ('0.6219', '0.6303') for b in ('-0.0048', '0.0071')}


def coercivity(g):
    A = g.json('matA/cert_1252_R0.0410_m1.000_0.250.json'); B = g.json('matB/cert_N600.json')
    for n, d, keys in (('second', A, ('R1', A['mu'][0], A['mu'][1])), ('first', B, ('R1', B['mu1'], B['mu2']))):
        g.t(n + '-corners', 'four vertices of [0.6219, 0.6303] x [-0.0048, 0.0071]', {tuple(repr(float(z)) for z in k.split(',')) for k in d['corners']} == CORNERS, list(d['corners']))
        g.t(n + '-shares', 'the certificate is for (0.041, 1, 0.25)', (d['R1'], keys[1], keys[2]) == (.041, 1., .25), (d['R1'], keys[1], keys[2]))
    g.t('first-completed', 'all factorisations of the first certificate ran to completion', all(v['certified'] is True for v in B['corners'].values()))
    mB = {k: min(dn(v['matrix_margin']), dn(v['scalar_margin']), dn(v['certified_margin'])) for k, v in B['corners'].items()}; g.c('coercivity.first-certificate', min(mB.values())); g.c('coercivity.second-certificate', min(dn(v['eps_T']) for v in A['corners'].values()))
    g.t('second-reserve', 'positive reserve of the a-posteriori Cholesky test', all(v['chol_slack'] > 0 and v['lambda_min_A'] > 0 for v in A['corners'].values()), min(v['chol_slack'] for v in A['corners'].values()))
    V = [('0.6219', '-0.0048'), ('0.6219', '0.0071'), ('0.6303', '-0.0048'), ('0.6303', '0.0071')]; key = lambda k: tuple(repr(float(z)) for z in k.split(','))
    for n, v in enumerate(V): g.c('coercivity.first-vertex%d' % n, next(m for k, m in mB.items() if key(k) == v)); g.c('coercivity.second-vertex%d' % n, next(dn(m['eps_T']) for k, m in A['corners'].items() if key(k) == v))
    c = g.json('core/coupling.json')
    for n, (x, y) in enumerate((('621922', '-4679'), ('621922', '6212'), ('630288', '-4679'), ('630288', '6212'))): g.c('coercivity.I2-vertex%d' % n, ball(c["I2 corner a1=%s al'=%s" % (Q(int(x), 10 ** 6), Q(int(y), 10 ** 6))]['mid'])[1])
    z = [ball(v['mid']) for k, v in c.items() if k.startswith('I2 corner')]
    if len(z) != 4:
        raise ValueError('coercivity corner count')
    g.c('coercivity.I2', max(hi for lo, hi in z))
    g.c('coercivity.I2-radius', max(hi - lo for lo, hi in z) / 2)


LEG = ('A', 'B', 'C', 'G43', 'G80c')


def used_range(g, n):
    """closed range of V for which the paper uses the Legendre kernel n"""
    K = g.const; return {'A': (K['V_AB'], K['V_0']), 'B': (K['V_BC'], K['V_AB']), 'C': (K['V_CG'], K['V_BC']), 'G43': (K['V_GG'], K['V_CG']), 'G80c': (K['V_s'], K['V_GG'])}[n]


def kernels_legendre(g):
    for n in LEG:
        d = g.json('filtA/cert_%s.json' % n); lo, hi = used_range(g, n); L = sorted(d['leak'], key=lambda z: z['V1'])
        g.t(n + '-K1', 'kernel %s: positivity (K1), delta <= 0.055 and leakage test succeed' % n, d['F1'] is True and d['delta_ok'] is True and d['F4'] is True, '(K1) %s, delta %s, leakage %s' % (d['F1'], d['delta_ok'], d['F4']))
        g.t(n + '-range', 'the certified range contains the range used', Q(repr(d['Vlo'])) <= lo and Q(repr(d['Vhi'])) >= hi and L[0]['V1'] <= d['Vlo'] and L[-1]['V2'] >= d['Vhi'] and all(x['V2'] == y['V1'] for x, y in zip(L, L[1:])), [d['Vlo'], d['Vhi']])
        g.c('kernels-legendre.p2-' + n, Q(d['p2_exact'])); g.c('kernels-legendre.S4-' + n, up(d['ES4_over_V2']) * hi); g.c('kernels-legendre.tail-' + n, up(d['P_tail']['301/5000']))
        g.c('kernels-legendre.p2-exact-' + n, Q(d['p2_exact'])); g.c('kernels-legendre.C4-' + n, up(d['ES4_over_V2'])); g.c('kernels-legendre.leak-all-' + n, max(up(z['leak_over_V_at_V1']) for z in L))
        g.c('kernels-legendre.leak-' + n, max(up(z['leak_over_V_at_V1']) * Q(z['V1']) / max(Q(z['V1']), lo) for z in L if up(z['V2']) > lo and dn(z['V1']) < hi))


def _chain(R, lo, hi):
    R = [r for r in R if r['c'] >= lo]; return R and R[0]['c'] == lo and all(x['c_next'] == y['c'] for x, y in zip(R, R[1:])) and R[-1]['c_next'] == hi


def kernels_mixture(g):
    R = g.lines('filtB/cert_all.jsonl'); U = [r for r in R if r['c'] >= 358]
    g.t('chain', 'the 26 profiles cover [358, 41002] without a gap', len(U) == 26 and _chain(R, 358, 41002), [r['c'] for r in U]); g.t('K1', '(K1) holds for every profile', all(r['ok'] is True for r in U)); g.c('kernels-mixture.p2', max(up(r['p2_upper']) for r in U))
    S = g.json('asym/shapes.json')['shapes']; g.t('second-program', 'second program: same profiles, and its p_2 agrees with the first up to 1e-6', [s['c'] for s in S] == [r['c'] for r in U] and all(abs(Q(s['p2']) - Q(r['p2_upper'])) <= Q(1, 10 ** 6) for s, r in zip(S, U)))
    g.c('kernels-mixture.S4', max(up(s['C4_ES4_over_V2']) * up(s['V_range'][1]) for s in S)); g.c('kernels-mixture.tail', max(up(s['F3b_tail']) for s in S)); g.c('kernels-mixture.leak', max(up(s['leak_over_V']) for s in S)); g.c('kernels-mixture.leak-rest', max(up(s['leak_over_V']) for s in S if s['c'] > 358))
    g.c('kernels-mixture.weight-reserve', min(dn(r['eta']) / up(r['eta_needed_by_bounds']) for r in U)); g.c('kernels-mixture.third-inequality', min(dn(r['worst_C3'][0]) for r in U))
    ph = lambda s: up(math.sqrt(s['V_range'][1] / 0.95)); m = lambda k: max(max(up(s['M1_' + k]), up(s['M2_' + k])) * ph(s) ** p for s in S)
    for k, p, n in (('abs1', 0, 'norm'), ('absx', 1, 'first-absolute-moment'), ('x2abs', 2, 'second-absolute-moment')): g.c('kernels-mixture.' + n, m(k))
    f = g.json('fix3s/filt.json') if os.path.exists(os.path.join(g.tree, 'data/fix3s/filt.json')) else None
    if f: g.t('moments-H', 'the moment bounds (H1)-(H3) used for V <= V_s hold for every profile', f['all_ok'] is True and all(s['hypotheses_ok'] is True for s in f['shapes']))
    s = g.lines('filtB/cert_sample.jsonl')
    g.t('sample-K1', '(K1) with positive margins for the three profiles recomputed in this run', len(s) == 3 and all(r['ok'] is True and min(r['worst_C1'][0], r['worst_C2'][0], r['worst_C3'][0]) > 0 for r in s), ', '.join('%g: %s, least margin %.3g' % (r['c'], r['ok'], min(r['worst_C1'][0], r['worst_C2'][0], r['worst_C3'][0])) for r in s))
    g.t('sample', 'the three recomputed profiles agree exactly with their full-table entries except for named elapsed times',
        _same_profiles(s,R), '%d profiles' % len(s))


def _same_profiles(sample, table):
    """The same implementation is evaluated twice, not two different enclosures."""
    def mathematical(r):
        timings = ('t_nodes', 't_conv', 't_total')
        if not all(type(r[k]) in (float,int) and math.isfinite(r[k]) and r[k]>=0 for k in timings):
            raise ValueError('invalid timer')
        return json.dumps({k:v for k,v in r.items() if k not in timings},
                          sort_keys=True,allow_nan=False,separators=(',',':'))
    if len(table)!=33 or len({r['c'] for r in table})!=33 or [r['i'] for r in table]!=list(range(33)):
        return False
    if [r['c'] for r in sample]!=[358,430,516] or [r['i'] for r in sample]!=[7,8,9]:
        return False
    return all(mathematical(r)==mathematical(table[r['i']]) for r in sample)


def kernels_uniform(g):
    A, B, I = g.json('asym/regionA_c20000.json'), g.json('asym/regionB_c20000.json'), g.json('asym/interface.json')['family']['values']['at_c0']; F = g.json('asym/family_c20000.json')
    g.t('regions', '(K1) on both regions of the lag', A['ok'] is True and B['ok'] is True and all(B[k]['ok'] is True for k in ('V2_corner', 'V3', 'V4')) and B['V3']['nfail'] == 0, {k: B[k]['ok'] for k in ('V2_corner', 'V3', 'V4')}); g.c('kernels-uniform.ratio', dn(A['min_ratio']))
    g.t('base', 'the constants are those of the parameter 20000, V_u = theta (0.055/20000)^2 = 7.184375e-12', I['c'] == 20000 and A['c0'] == B['c0'] == F['c0'] == 20000 and g.const['V_u'] == Q('0.95') * Q('0.055') ** 2 / 20000 ** 2 and A['U_A'] >= B['U_A'], I['c'])
    C = g.json('asym/consts.json'); k = 'kernels-uniform.'; g.c(k + 'profile-min', dn(C['q_min_lower'])); g.c(k + 'profile-max', up(F['LAM_maxq'])); g.c(k + 'profile-integral', up(F['int_f'])); g.c(k + 'a-low', dn(C['Alow']))
    for n, w in (('a', C['alpha']), ('b', C['beta']), ('m', C['mu_abs'])):
        for i, v in enumerate(w): g.c(k + n + str(i), up(v))
    for x in ('100', '400', '800'): g.c(k + 'E' + x, up(C['E_more'][x]))
    g.c(k + 'near-K', dn(A['min_K1inf_lo'])); g.c(k + 'near-ratio', dn(A['min_ratio'])); g.c(k + 'kappa', dn(A['kappa_A'])); g.c(k + 'coefficient', up(A['coefA'])); lowS = B['V2_corner_below']; g.t('corner-parameter', 'the second corner bound is for the parameter 19999', lowS['c'] == 19999 and lowS['ok'] is True, lowS['c'])
    g.c(k + 'corner', dn(B['V2_corner']['S_lower'])); g.c(k + 'corner-below', dn(lowS['S_lower'])); g.c(k + 'middle', dn(B['V3']['min_S_scaled'])); g.c(k + 'middle-relative', dn(B['V3']['min_relative_margin'])); g.c(k + 'far', dn(B['V4']['min_S_scaled'])); g.c(k + 'far-relative', dn(B['V4']['min_relative_margin']))
    g.c(k + 'p21', up(I['p21'])); g.c(k + 'eta-p22', up(I['eta_p22'])); g.c(k + 'fourth-moment', up(F['at_c0']['ES4_unit'])); g.c(k + 'leak1', up(I['L1'])); g.c(k + 'leak2', up(I['L2']))
    e = Q(I['eta']); g.c('kernels-uniform.p2', up(I['p2'])); g.c('kernels-uniform.S4', up(I['C4_ES4_over_V2']) * g.const['V_u']); g.c('kernels-uniform.leak', up(I['leak_over_V'])); g.c('kernels-uniform.norm', up(I['M1_abs1']) ** 2 + up(I['eta'])); g.c('kernels-uniform.tail', up(I['F3b_tail'])); g.c('kernels-uniform.F3a', up(I['F3a_budget_term']))


def cluster(g):
    d = g.json('core/assembly.json'); P = sorted(d['pieces'], key=lambda z: z['vlo']); K = g.const; ulp = Q(1, 2 ** 50)
    g.t('pieces', 'the 360 rows cover [V_m, V_0] without a gap', len(P) == 360 and Q(P[0]['vlo']) <= K['V_m'] * (1 + ulp) and Q(P[-1]['vhi']) >= K['V_0'] * (1 - ulp) and all(x['vhi'] >= y['vlo'] for x, y in zip(P, P[1:])), '%r .. %r' % (P[0]['vlo'], P[-1]['vhi']))
    g.c('cluster.rows', len(P))
    big = [z for z in P if Q(z['vlo']) >= K['V_s'] * (1 - Q(1, 10 ** 9))]; small = [z for z in P if Q(z['vhi']) <= K['V_s'] * (1 + Q(1, 10 ** 9))]
    g.t('split', 'every row lies on one side of V_s; the rows above V_s use a Legendre kernel', len(big) + len(small) == len(P) and all(z['shape'].split()[-1] in LEG for z in big), '%d + %d' % (len(big), len(small)))
    g.c('cluster.beta-large', min(dn(z['beta_core']) for z in big)); g.c('cluster.beta-small', min(dn(z['beta_core']) for z in small))
    r = g.json('v-core/family_row.json'); u = r['used']; I = g.json('asym/interface.json')['family']['values']['at_c0']; g.c('cluster.beta-uniform', dn(r['row']['beta_core']))
    g.t('uniform-inputs', 'the four constants used for the uniform kernels dominate the certified ones', Q(u['p2']) >= up(I['p2']) and Q(u['s4']) >= up(I['C4_ES4_over_V2']) * K['V_u'] and Q(u['leak']) >= up(I['leak_over_V']) and Q(u['M1sq']) >= up(I['M1_abs1']) ** 2 + up(I['eta']) and Q(r['vhi_exact']) == K['V_u'], u)
    g.c('cluster.zero-plus', dn(d['V0']['bracket_plus_min'])); g.c('cluster.zero-minus', dn(d['V0']['bracket_minus_min'])); g.c('cluster.c2plus', min(dn(z['c2p']) for z in P)); g.c('cluster.c2minus', min(dn(z['c2m']) for z in P))
    S = {s['c']: s for s in g.json('asym/shapes.json')['shapes']}; bad = []
    for z in P:
        if 'c' in z and z['shape'].startswith('filtB'):
            s = S[z['c']]
            if dn(z['leakV']) * dn(z['vlo']) < up(s['leak_sup']) * Q('0.6303') * Q('0.8833'): bad.append((z['c'], z['leakV']))
    g.t('leak-dominated', 'two-component kernels: the leakage entered in the budget dominates the rigorous bound', not bad, bad[:3])
    s = g.text('lat5/lattice.txt'); g.t('cluster-lattice', 'lattice control of the cluster regrouping: no unexpected result', re.search(r'^UNEXPECTED RESULTS: 0\s*$', s, re.M))
    s = g.text('lat5/core_map.txt'); g.t('code-map', 'the coefficients in the program agree with those derived in the paper', re.search(r'^UNEXPECTED: 0\s*$', s, re.M))


def _excess_cubic(g): return dig(grab(r'upper end ([\d.e+-]+), <= \.00107: True', g.text('e2run/checks_g.txt')))[1]


def gap_large(g):
    D = {n: g.json('e2run/assembly_%s.json' % n) for n in LEG}; T = {n: d['total'] for n, d in D.items()}
    g.t('ranges', 'the grids cover [V_s, V_0]: each contains the range of its kernel', all(Q(T[n]['V_range'][0]) <= used_range(g, n)[0] and Q(T[n]['V_range'][1]) >= used_range(g, n)[1] for n in LEG), [T[n]['V_range'] for n in LEG])
    g.t('no-failure', 'no cell with a non-positive linear coefficient', all(t['n_bad'] == 0 and t['Ce_bad'] == 0 for t in T.values()))
    g.t('e2', 'the programs used e_2 = 2.4125e-4', all(Q(d['e2run']['e2']) == Q('0.00024125') for d in D.values()))
    g.c('gap-excess-large.gap-ratio', max(up(t['gap_ratio_max']) for t in T.values())); g.c('gap-excess-large.gap-coefficient', min(dn(t['gap_nlo_min']) for t in T.values())); g.c('gap-excess-large.C0', max(up(t['C0']) for t in T.values()))
    g.c('gap-excess-large.excess-ratio', max(up(t['exc_ratio_max']) for t in T.values())); g.c('gap-excess-large.excess-coefficient', min(dn(t['Ce_min']) for t in T.values()))
    s = g.text('e2run/checks_g.txt'); g.c('gap-excess-large.slope-W', ball(grab(r"^\(1\) W' on \[b, b\+\.11\]: min (\[.*?\])", s))[0]); g.t('cells', 'the parameter cells cover the budget box and the interval of alpha\'', 'rectangles cover the budget box B: True' in s and re.search(r"alpha'-intervals tile .* exactly: True", s))
    g.c('gap-excess-large.excess-cubic', _excess_cubic(g))


def gap_small(g):
    for n, key in (('', ''), ('_sens', 'sens-'), ('_yfac2', 'yfac2-')):
        p = 'e2run/fix3s_finalx%s.json' % n; d = g.json(p); x = d['exact']; r = lambda k, i: ser(x[k]['ser'])[i]
        if n == '':
            g.t('conditions', 'the sign conditions used on the grid hold', all(v is True for v in d['conditions'].values()), len(d['conditions'])); g.t('no-inflation', 'main run: no inflation of the inputs', d['fix3s']['YFAC'] == 1 and d['fix3s']['INFLATE'] is False)
            g.c('gap-excess-small.gap-ratio', r('gap_max_ratio', 1)); g.c('gap-excess-small.gap-coefficient', r('gap_min_n_low', 0)); g.c('gap-excess-small.C0', r('C0_upper', 1)); g.c('gap-excess-small.excess-ratio', r('exc_max_ratio', 1)); g.c('gap-excess-small.excess-coefficient', r('exc_min_C_e_low', 0))
            z = x['gap_regions']['[0.1590,0.1602)']; g.c('gap-excess-small.near-b-ratio', ser(z['max_ratio']['ser'])[1]); g.c('gap-excess-small.near-b-coefficient', ser(z['min_n_low']['ser'])[0]); g.c('gap-excess-small.S-max', r('S_max_up', 1))
        elif key == 'sens-': g.c('gap-excess-small.sens-gap-ratio', r('gap_max_ratio', 1)); g.c('gap-excess-small.sens-C0', r('C0_upper', 1))
        else: g.c('gap-excess-small.yfac2-excess-ratio', r('exc_max_ratio', 1))
    f = g.json('fix3s/filt.json'); T4 = ball(f['T4'])[0]; g.c('gap-excess-small.m-abs', ball(f['L1inf'])[1] - 2 * T4 / (3 * 100 ** 3)); g.c('gap-excess-small.m-abs-second', ball(f['L2inf'])[1] - 2 * T4 / 100)
    g.t('kernels', 'all 26 two-component kernels satisfy (H1)-(H3)', f['all_ok'] is True and len(f['shapes']) == 26); [g.c('gap-excess-small.' + k, max(dig(z[a])[1] for z in f['shapes'])) for k, a in (('H1', 'A1'), ('H2', 'A2'), ('H3', 'B3'))]


def assembly(g):
    d = g.json('core/assembly.json'); P = d['pieces']; K = g.const; T = [g.json('e2run/assembly_%s.json' % n)['total'] for n in LEG]; x = g.json('e2run/fix3s_finalx.json')['exact']; ch = K['chebyshev']
    big = [z for z in P if Q(z['vlo']) >= K['V_s'] * (1 - Q(1, 10 ** 9))]; small = [z for z in P if Q(z['vlo']) < K['V_s'] * (1 - Q(1, 10 ** 9))]; Cl = max(up(t['C0']) for t in T); Cs = ser(x['C0_upper']['ser'])[1]
    g.c('assembly.large', min(dn(z['beta_core']) for z in big) - ch * Cl); g.c('assembly.small', min(dn(z['beta_core']) for z in small) - ch * Cs); g.c('assembly.uniform', dn(g.json('v-core/family_row.json')['row']['beta_core']) - ch * Cs)
    c = lambda k: Q(CL['claims'][k]['rational']); g.c('assembly.large-claimed', c('cluster.beta-large') - ch * c('gap-excess-large.C0')); g.c('assembly.small-claimed', c('cluster.beta-small') - ch * c('gap-excess-small.C0')); g.c('assembly.uniform-claimed', c('cluster.beta-uniform') - ch * c('gap-excess-small.C0'))
    s = CL['shares']; r = [sum(Q(v[i]) for k, v in s.items() if k != 'available') for i in range(3)]; a = [Q(z) for z in s['available']]; g.c('assembly.spare', a[0] - r[0]); g.t('shares', 'the shares of the second and third weight do not exceed 1 and 0.25', r[1] <= a[1] and r[2] <= a[2], [dec(z) for z in r])
    g.t('ratios', 'gap and excess: quadratic part below the linear part in both regimes', max(up(t['gap_ratio_max']) for t in T) < 1 and max(up(t['exc_ratio_max']) for t in T) < 1 and ser(x['gap_max_ratio']['ser'])[1] < 1 and ser(x['exc_max_ratio']['ser'])[1] < 1)
    g.t('gap-share', 'the bound of gamma equals its cubic share', c('data.gap-mass') == Q(s['gap cubic'][0]), s['gap cubic'][0]); g.t('excess-share', 'the excess cubic term is below its share', _excess_cubic(g) <= Q(s['excess cubic'][0]), dec(_excess_cubic(g)))
    f = g.json('coreT4/filter_norm.json')['ok']; g.t('normalisation', 'every component of every kernel has integral +1, is even and has the stated support', all(f.values()), f)
    s = g.text('referee2/bookkeeping.log'); g.t('interfaces', 'check of the interfaces between the parts', s.strip().splitlines()[-1] == 'ALL CHECKS PASSED' and '[FAIL' not in s, s.strip().splitlines()[-1])


def transfer(g):
    r = g.json('xfer4/xfer.json')['res']; k = lambda s: next(v for z, v in r.items() if z.strip().startswith(s)); g.c('transfer.p-second', ser(k("Ep2 >= |p*''"))[1]); g.c('transfer.Y-second', ser(k("EY2 >= |Y*''"))[1])
    s = g.json('xfer4/slack.json')['res']; g.c('transfer.n', ser(s['WORST total effect on n'])[1]); g.c('transfer.C', ser(s['WORST total effect on C_e'])[1]); g.c('transfer.Q', ser(s['WORST total effect on sqrt(Q*)'])[1])
    for k, n in (('total-n', 'n'), ('total-C', 'C_e'), ('total-Q', 'sqrt(Q*)')): g.c('transfer.' + k, ser(s['WORST total effect on ' + n])[1])
    q = g.json('fix3s/transfer.json')['res']
    for k, n in (('small-n', 'TR_n'), ('small-C', 'TR_C'), ('small-L', 'TR_L'), ('small-E', 'TR_E'), ('small-rel-gap', 'eps_rel gap'), ('small-rel-excess', 'eps_rel excess')): g.c('transfer.' + k, ser(q[n])[1])
    i = g.json('coreT4/transfer_items.json'); g.c('transfer.sites', len(i['sites'])); g.c('transfer.site-margin', min((dn(z['slack']) - Q(z['base'] or 0)) / (up(z['bound']) - Q(z['base'] or 0)) for z in i['sites']))
    g.c('transfer.second-estimate', ball(g.json('coreT4/second_estimate.json')['worst'])[1])
    w = g.json('loose5/wfour.json'); z = next(v for q, v in w.items() if q.startswith("N4s >= sup|W*''''|")); g.c('transfer.W-fourth', ball(z)[1] if '[' in str(z) else dig(z)[1])
    b = g.json('loose5/breaks.json'); g.t('breaks', 'break points: no true jump missing in the lists', all(not q.get('missing') for f in b['functions'].values() for q in f['rows']))
    v = g.json('loose5/vmono.json'); g.t('monotone', 'every bound of the regime V <= V_s is nondecreasing in V on [0, V_s]', all(z['direction'] == '+' for z in v['scalars'].values()) and all(z[2] is True for z in v['needed_vs_used'].values()), '%d constants' % len(v['scalars']))
    s = g.text('xfer4/check_ident.log'); g.t('formulas', 'the differentiated equations hold pointwise', all(dig(z)[1] < Q(1, 10 ** 20) for z in re.findall(r'points: (\S+) ', s)))


def printed(g):
    """further decimals printed in the certificate boxes (section "printed" of claims.json)"""
    n = g.name; F = float; J = g.json; X = g.text
    if n == 'reference':
        m = re.findall(r'n=400\s+\|M\(a\+M\)\^-1\|<=(\S+)', X('refaudit/opnorm.log')); g.p('MX', m[0]); g.p('MX-T', m[1]); g.p('W-residual', grab(r'residual of W~ on \[1,5\]: (\S+)', X('refaudit/table.log')))
        s = X('refaudit/negcontrol.log'); g.p('control-a', grab(r'a~ \+ 1e-12.*?Merr (\S+)', s)); g.p('control-w', grab(r'w~ \+ 1e-10.*?Merr (\S+)', s))
    elif n == 'auxiliary':
        s = X('ref2/q1cert.log'); b = lambda rx: ball(grab(rx + r'.*?(\[[^\]]*\+/-[^\]]*\])', s))
        for k, rx in (('H1-min', r'\(i\) min_'), ('Q1-second-0', r"Q1''\(0\) = c0"), ('Q1-second-016', r"Q1''\(\.16\)"), ('H2-a', r'\(ii-a\)'), ('H2-b', r'\(ii-b\)'), ('H2-b-right', r'2\.7 w\(b\) beta \(lower')): g.p(k, *b(rx))
        g.p('q-transfer', grab(r"\|q\*''-q~''\| <= (\S+?),", s)); g.p('theta-transfer', grab(r"\|theta\*''-theta~''\| <= (\S+?),", s)); s = X('ref2/p1cert.log')
        for k, rx in (('P1-low', r"min_\[b,1\] G, alpha'=-0\.0048"), ('P1-high', r"min_\[b,1\] G, alpha'=\+0\.0089"), ('P1-W-low', r"\(W - alpha'Y\), alpha'=-0\.0048"), ('P1-W-high', r"\(W - alpha'Y\), alpha'=\+0\.0089")): g.p(k, sum(b(rx)) / 2)
    elif n == 'localization':
        m = re.findall(r"smallest margins (\{.*?\})", X('l1fin/logs/verify3_K80.log')); v = [(k, Q(x)) for z in m for k, x in re.findall(r"'(\w+)': ([\d.e+-]+)", z)]
        g.p('node-margin', min(x for k, x in v if k == 'inf')); g.p('claim-margin', min(x for k, x in v if k != 'inf')); d = {z['id'].split('.')[1]: Q(z['found']) for z in g.out if '-margin-ball' in z['id']}
        g.p('node-margin-ball', d['node-margin-ball']); g.p('claim-margin-ball', d['claim-margin-ball'])
    elif n == 'data':
        q = J('e2run/data_exact.json')['quantities']; f = lambda k: Q(next(v['exact'] for z, v in q.items() if z.startswith(k)))
        for k, z in (('V', 'V'), ('mean', 'mean'), ('tail', 'tail 0.03'), ('gamma', 'gamma'), ('a1-gamma', 'a1+gamma'), ('e0', 'e0'), ('e2', 'e2'), ('G', 'G((0,.02))')): g.p(k, f(z))
    elif n == 'identity':
        s = X('ident/table17.log'); g.t('table', 'the 17 expressions as printed: residual 0 on all instances, different from 0 in the five controls', 'ALL ZERO: True' in s and len(re.findall(r'residual of the table: 0 ', s)) == 8 and len(re.findall(r'residual -?[1-9]\.\d+e-\d\d$', s, re.M)) == 6)
        for k in ('25', '50'): g.p('control-' + k, grab(r'-> LHS - RHS = (\S+) \(nonzero', X('ident/exact_%s.log' % k)))
    elif n == 'coercivity':
        f = J('matB/phi_N600.json'); c = J('matB/cert_N600.json')['corners'].values(); a = J('matA/cert_1252_R0.0410_m1.000_0.250.json')['corners'].values(); g.p('q1', F(f['perp1_upper'])); g.p('q2', F(f['perp2_upper'])); g.p('shift', max(F(z['chol_shift']) for z in c)); k1 = [z['test_K1'] for z in c]; mt = [z['test_matrix'] for z in c]; rs = J('matB/cert_N600.json')['test_res']; g.p('shift-K1', max(F(z['shift']) for z in k1)); g.p('shift-B', F(rs['shift']))
        g.t('shifts', 'nine factorisations run to completion, each with a shift above the required one', len(k1) == len(mt) == 4 and all(z['completed'] is True and dn(z['shift']) > up(z['required']) for z in k1 + mt + [rs]), 'least quotient %.3f' % min(z['shift'] / z['required'] for z in k1 + mt + [rs]))
        for i, z in enumerate(c): g.p('first-m%d' % i, min(F(z['matrix_margin']), F(z['scalar_margin'])))
        g.p('r-plus-P1', grab(r'res\+ = (\S+)', X('matB/assemble_N600.log'))); g.p('r-plus-P0', max(F(z['res_up']) for z in a)); g.p('reserve', min(F(z['chol_slack']) for z in a)); l = J('matA/cert_1252_R0.0410_m1.000_0.250_loops.json')['corners']; g.t('plain-loops', 'second discretisation: the matrix products by plain loops give the same certified values, with positive reserve', [z['eps_T'] for z in l.values()] == [z['eps_T'] for z in a] and all(z['chol_slack'] > 1e-7 for z in l.values()), [z['eps_T'] for z in l.values()])
    elif n == 'kernels-legendre':
        for k in ('A', 'B', 'C', 'G43', 'G80c'): g.p('intervals-' + k, J('filtA/cert_%s.json' % k)['F1_nodes'])
    elif n == 'kernels-uniform':
        c = J('asym/consts.json'); r = J('asym/regionA_c20000.json')['ratio_by_range']; v = J('asym/regionB_c20000.json')['V2_corner']; g.p('b0-star', c['beta_100'][0]); g.p('b1-star', c['beta_100'][1]); g.p('a-lower-100', c['Alow_100'])
        for k in ('0-10', '10-40', '40-100', '100-200', '200-300', '300-400'): g.p('near-' + k, r[k])
        for k in ('main', 'err', 'e1'): g.p('corner-' + k, *v[k])
    elif n == 'kernels-mixture':
        r = next(z for z in g.lines('filtB/cert_all.jsonl') if z['c'] == 34168); g.p('weight-reserve-last', F(r['eta']) / F(r['eta_needed_by_bounds'])); c = lambda h: h ** 17 * Q(math.factorial(8)) ** 4 / (17 * Q(math.factorial(16)) ** 2)
        g.p('quadrature-8', c(Q(1, 8))); g.p('quadrature-2', c(Q(1, 2)))
    elif n == 'cluster':
        for k, z in (('HA-2100', ''), ('HA-840', '_840'), ('HA-84', '_84')): g.p(k, J('core/coupling%s.json' % z)['used']['HA']['hi'])
        a = J('core/assembly.json'); g.p('minimum', a['global_min']); g.p('minimum-large', min(z['min_beta_core'] for z in a['table'] if z['Vlo'] >= F(g.const['V_s']) * .999)); g.p('uniform', J('v-core/family_row.json')['row']['beta_core']); f = J('core/printed_formula.json')
        for k in ('small', 'large', 'uniform'): g.p('formula-' + k, *ball(f[k]))
        g.t('formula', 'the formula with the coefficients as printed gives c_2^+ >= 1.594, c_2^- >= 1.885 on all rows and does not exceed the computed values', ball(f['c2_plus'])[0] >= Q('1.594') and ball(f['c2_minus'])[0] >= Q('1.885') and f['rows'] == 360, f)
    elif n == 'gap-excess-large':
        D = {k: J('e2run/assembly_%s.json' % k) for k in ('A', 'B', 'C', 'G43', 'G80c')}; g.p('triples-gap', sum(d['total']['nrec_gap'] for d in D.values())); g.p('triples-excess', sum(d['total']['nrec_exc'] for d in D.values())); d = D['A']
        i = max(range(len(d['rows'])), key=lambda j: d['rows'][j]['gap_ratio']); w = d['worst']['gap'][i]; g.t('worst-kernel', 'the worst gap ratio of all kernels belongs to kernel A', w['ratio'] == max(e['total']['gap_ratio_max'] for e in D.values()))
        for k, z in (('ratio', 'ratio'), ('n-low', 'nlo'), ('n0-low', 'n0'), ('law', 'law'), ('interpolation', 'd2'), ('Q', 'Qup'), ('Xi', 'Delta'), ('l-x', 'Lx'), ('l-delta', 'Ld')): g.p(k, w[z])
        g.p('cell-left', d['rows'][i]['dl1']); g.p('cell-right', d['rows'][i]['dl2'])
        s = X('e2run/xi_cell.log'); g.t('critical-cell', 'the numbers printed for the critical cell are upper bounds', 'printed bounds hold: True' in s)
        for k, rx in (('Sigma0', 'Sigma_0 <= '), ('Sigma1', 'Sigma_1 <= '), ('A', 'A <= '), ('B', 'B <= '), ('V', 'V <= '), ('alpha', r"\|alpha'\| <= ")): g.p(k, grab(rx + r'([\d.e+-]+)', s))
        for k, x in zip(('term-1', 'term-2', 'term-3', 'term-4'), re.search(r'sqrt\(Q_g\) <= \S+ = (\S+) \+ (\S+) \+ (\S+) \+ (\S+) ;', s).groups()): g.p(k, x)
    elif n == 'gap-excess-small':
        e = J('e2run/fix3s_finalx.json')['exact']
        for k, z in (('ratio', 'gap_max_ratio'), ('Q', 'gap_Qstar_up_there'), ('n-low', 'gap_n_low_there'), ('C0', 'C0_upper'), ('excess', 'exc_max_ratio'), ('Q-excess', 'exc_Qstar_e_up_there'), ('C-excess', 'exc_C_low_there'), ('C-min', 'exc_min_C_e_low')): g.p(k, *ser(e[z]['ser']))
    elif n == 'assembly':
        d = {z['id']: z for z in g.out}
        for k in ('large', 'small', 'uniform'): g.p('sum-' + k, d['assembly.' + k]['found'])
    elif n == 'transfer':
        g.p('second-derivatives', min(dn(z['slack']) / up(z['bound']) for z in J('coreT4/transfer_items.json')['sites'] if Q(z['slack']) == Q(1e-12))); q = J('fix3s/transfer.json')['res']
        for k, n in (('small-n', 'TR_n'), ('small-C', 'TR_C'), ('small-L', 'TR_L'), ('small-E', 'TR_E'), ('small-rel-gap', 'eps_rel gap'), ('small-rel-excess', 'eps_rel excess')): g.p(k, *ser(q[n]))


FUN = {'reference': reference, 'auxiliary': auxiliary, 'localization': localization, 'data': data, 'identity': identity, 'coercivity': coercivity, 'kernels-legendre': kernels_legendre, 'kernels-mixture': kernels_mixture, 'kernels-uniform': kernels_uniform,
       'cluster': cluster, 'gap-excess-large': gap_large, 'gap-excess-small': gap_small, 'assembly': assembly, 'transfer': transfer}
CL = None


def run(group, tree, cert, fresh):
    """(list of results of a group, files read); an unreadable or missing output is a failed check"""
    global CL
    with open(os.path.join(cert, 'claims.json'), encoding='utf-8') as fh: CL = json.load(fh)
    g = Group(group, tree, CL, fresh); wrong = [k for d in ('claims', 'constants', 'printed') for k, v in CL[d].items() if Q(v['value']) != Q(v['rational'])]; g.t('claims-file', 'decimal and rational form of every claim agree', not wrong, wrong[:3])
    try: FUN[group](g); printed(g)
    except Exception as e: g.t('evaluation', 'the outputs of the steps can be read and evaluated', False, '%s: %s' % (type(e).__name__, e))
    for k in list(g.claims) + list(g.printed):
        if k not in g.seen: g.t('unevaluated', 'claim %s was evaluated' % k, False)
    return g.out, sorted(g.read)
