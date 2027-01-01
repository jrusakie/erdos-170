# Erdos Problem 170, certificate package.  Piece core: Section 8 and Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""core/filters.py -- filter functionals (F5) used by the core budget, per shape.

Legendre shapes A, B, C, G43, G80c (filtA's files, read only; exact rationals with python-flint fmpq_poly, filtA's exact.py imported read only):
  x in [-1,1] in units of delta, M(x) = sum m_j P_2j(x), int M = 1, K(u) = (M*M)(u) on [0,2] (even), S = delta U, U ~ K(|u|) du on [-2,2].
  exact rationals: mu2, mu4, p2 = 2 c^2 mu2, E|U|, E U^2 (= 2 mu2), E|U|^3, E U^4 (= 2 mu4 + 6 mu2^2);
  |M|_1 = int|M|: exact Bernstein sign subdivision of M on [0,1] (tiny root cells of width 2^-40 get width * sum|m_j|);
  t_KK(delta) = E[(b-|S|)^-2; |S| > b-2c] <= 2 sum_cells (b_lo - delta u_{k+1})^-2 int_cell K   (K >= 0: filtA's (F1)), increasing in delta;
  e1(delta, s0) = E(S - s0)_+ = int_{s0/delta}^2 (delta u - s0) K(u) du (exact), increasing in delta, decreasing in s0.
filtB shapes c >= 358 (data/filtB/cert_all.jsonl, leak_budget.json, read only): p2 in [p2_lo, p2_upper] (arb balls of filtB), s4 = (V/theta)^2 m4 with
  m4 <= m4_upper, |M1|_1 <= 1.07407/Z1, Z1 >= 1 - 49.26/c1^2 - 67.1/c1^3 (c1 = c/2 >= 100; filtB-01 section 5), |M2|_1 = 1 (M2 >= 0),
  sum eta_i |M_i|_1^2 = (1-eta)|M1|_1^2 + eta; EA1 <= sqrt(s2), EA3 <= sqrt(s2 s4) (Cauchy-Schwarz); t_KK <= (b-.11)^-2 s4/(b-.1)^4 (Markov);
  e1 <= 27/(512 s0^3) s4  (y - s0 <= 27 y^4/(256 s0^3) for y > s0).
  leak/V: the declared constants of leak_budget.json (a1 I2 = .6303 x .8829, bottom V of the interval), which dominate asym's rigorous majorant; rescaled to a1+ I2.
"""
import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
sys.path.insert(0, ROOT + '/code/filtA')
from exact import load_m, Shape, bern_signs
from flint import fmpq_poly

TH = fmpq(95, 100); CCUT = fmpq(1, 20)
B_LO = fmpq(1601971605, 10 ** 10)          # < b* = .16019716051723...
LEGENDRE = [('A', 'data/main/f9_t0.95_c13.27_e0.0024.npy', fmpq(1327, 100), 'cert_A.json', (1.122e-5, 1.63e-5)),
            ('B', 'data/main/f9_t0.95_c16_e0.0016.npy', fmpq(16), 'cert_B.json', (6.51e-6, 1.122e-5)),
            ('C', 'data/main/f9_t0.95_c21_e0.0009.npy', fmpq(21), 'cert_C.json', (1.5e-6, 6.51e-6)),
            ('G43', 'data/filtA/design/s435_e2.5e-4.npy', fmpq(87, 2), 'cert_G43.json', (4.49e-7, 1.5e-6)),
            ('G80c', 'data/filtA/design/s80_e4e-5_k5e-5.npy', fmpq(80), 'cert_G80c.json', (None, 4.49e-7))]    # None -> V_s

def fq(x):
    n, d = float(x).as_integer_ratio(); return fmpq(n, d)

def rat_up(x, digits=12):
    """a rational >= the arb x (decimal with the given digits)"""
    v = math.ceil(float(U(x).mid()) * 10 ** digits + 1) ; q = fmpq(v, 10 ** digits); assert arb(q) >= U(x); return q

def rat_down(x, digits=12):
    v = math.floor(float(L(x).mid()) * 10 ** digits - 1); q = fmpq(v, 10 ** digits); assert arb(q) <= L(x); return q

def V_s():
    return TH * (fmpq(55, 1000) / 358) ** 2                                # theta (.055/358)^2, exact

class Legendre:
    def __init__(s, name, fn, c, certfile):
        s.name, s.c = name, c
        mq = load_m(ROOT + '/' + fn); S = Shape(mq, J=0, nmax=0); s.M = S.M; s.K = S.K; s.mq = mq
        x = fmpq_poly([0, 1]); u = x
        I11 = lambda p: (lambda q: q(fmpq(1)) - q(fmpq(-1)))(p.integral()); I02 = lambda p: (lambda q: q(fmpq(2)) - q(fmpq(0)))(p.integral())
        assert I11(s.M) == 1
        s.mu2 = I11(x * x * s.M); s.mu4 = I11(x ** 4 * s.M); s.p2 = 2 * c * c * s.mu2
        s.K0 = I02(s.K); s.EU1 = 2 * I02(u * s.K); s.EU2 = 2 * I02(u ** 2 * s.K); s.EU3 = 2 * I02(u ** 3 * s.K); s.EU4 = 2 * I02(u ** 4 * s.K)
        assert s.K0 == fmpq(1, 2) and s.EU2 == 2 * s.mu2 and s.EU4 == 2 * s.mu4 + 6 * s.mu2 ** 2, 'moment identities'
        s.C4 = c ** 4 * s.EU4 / TH ** 2                                    # E S^4 / V^2
        s.M1 = s.l1_abs()
        s.cert = json.load(open(ROOT + '/data/filtA/' + certfile)); assert s.cert['p2_exact'] == str(s.p2), 'p2 differs from filtA'
        s.Kint = s.K.integral()
    def l1_abs(s, minw=fmpq(1, 2 ** 40)):
        M = s.M; I = M.integral(); bnd = sum((abs(m) for m in s.mq), fmpq(0)); tot = fmpq(0); st = [(fmpq(0), fmpq(1))]; s.ncells = 0
        while st:
            a, b = st.pop(); s.ncells += 1
            if bern_signs(M, a, b): tot += I(b) - I(a)
            elif bern_signs(-M, a, b): tot -= I(b) - I(a)
            elif b - a < minw: tot += (b - a) * bnd
            else: m = (a + b) / 2; st += [(a, m), (m, b)]
        return 2 * tot
    def delta(s, V):                                                       # arb ball of delta = c sqrt(V/theta)
        return arb(s.c) * (arb(V) / arb(TH)).sqrt()
    def tKK(s, dq, n=64):
        """upper bound (exact rational) of t_KK at the rational delta dq"""
        u0 = (B_LO - 2 * CCUT) / dq
        if u0 >= 2: return fmpq(0)
        pts = [u0 + (2 - u0) * fmpq(k, n) for k in range(n + 1)]; tot = fmpq(0)
        for a, b in zip(pts[:-1], pts[1:]):
            m = s.Kint(b) - s.Kint(a); assert m >= 0
            tot += m / (B_LO - dq * b) ** 2
        return 2 * tot
    def e1(s, dq, s0q):
        lo = s0q / dq
        if lo >= 2: return fmpq(0)
        u = fmpq_poly([0, 1]); G = ((dq * u - s0q) * s.K).integral(); return G(fmpq(2)) - G(lo)
    def summary(s):
        return dict(name=s.name, c=str(s.c), p2=float(s.p2), C4=float(s.C4), M1=float(s.M1), EU1=float(s.EU1), EU3=float(s.EU3), EU4=float(s.EU4), deg=s.M.degree(), l1_cells=s.ncells)

def filtB_shapes(cmin=358):
    C = {}
    for l in open(ROOT + '/data/filtB/cert_all.jsonl'):
        r_ = json.loads(l); C[int(r_['i'])] = r_
    BL = {}
    for r_ in json.load(open(ROOT + '/data/filtB/leak_budget.json'))['shapes']:   # declared constants, compared with the rigorous majorant of data/asym/shapes.json
        BL.setdefault(int(r_['i']), []).append(r_)
    out = []
    for i in sorted(C):
        r_ = C[i]
        if r_['c'] < cmin: continue
        assert r_['ok']
        c = int(r_['c']); cn = int(r_['c_next']); eta = r_['eta']
        Vtop = TH * (fmpq(55, 1000) / c) ** 2; Vbot = TH * (fmpq(55, 1000) / cn) ** 2
        recs = BL[i]; rb = [x for x in recs if int(x['c']) == c and abs(x['V'] - float(Vbot)) < 1e-6 * float(Vbot)]
        assert len(rb) == 1
        kb = max(range(len(rb)), key=lambda j: rb[j]['leak'] * rb[j]['V'])
        leakV_bot = rb[kb]['leak']; Vbot_f = rb[kb]['V']                   # a1 I2 L / Vbot_f with a1 I2 = .6303 * .8829 (L: sup over the interval, lam = lam_hi)
        c1 = fq(c) / 2; Z1lo = 1 - fmpq(4926, 100) / c1 ** 2 - fmpq(671, 10) / c1 ** 3
        M1 = arb(fmpq(107407, 100000)) / arb(Z1lo)
        etaa = arb(fq(eta)); M1sq = (1 - etaa) * M1 ** 2 + etaa
        p21 = arb(r_['p21'][0]) + arb(0, 1) * arb(r_['p21'][1]); p22 = arb(r_['p22'][0]) + arb(0, 1) * arb(r_['p22'][1])
        p2 = (1 - etaa) * p21 + etaa * p22
        assert U(p2) <= arb(r_['p2_upper']) * (1 + 1e-12)
        assert abs(r_['lam_hi'] - .22 / c) < 1e-15 and abs(eta - 5 * c ** -1.5) < 1e-15 * eta
        out.append(dict(i=i, c=c, c_next=cn, eta=eta, Vtop=Vtop, Vbot=Vbot, p2=p2.union(arb(r_['p2_upper'])), m4=arb(r_['m4_upper']), M1sq=M1sq, leakV_bot=leakV_bot,
                        Vbot_f=Vbot_f, lam_hi=r_['lam_hi'], Z1lo=float(Z1lo)))
    return out

if __name__ == '__main__':
    import time
    t0 = time.time(); out = {'legendre': {}, 'filtB': []}
    xs = (arb(fmpq(4679, 10 ** 6)) * U(arb(json.load(open(OUT + 'onevar.json'))['const beta0']['mid'])) / L(arb(json.load(open(OUT + 'onevar.json'))['const omF_pos_lo']['mid']))).sqrt()
    s0q = rat_down(arb(B_LO) - arb(CCUT) - U(xs), 9)
    for name, fn, c, cf, rng in LEGENDRE:
        S = Legendre(name, fn, c, cf); dtop = fmpq(55, 1000); Vtop = TH * (dtop / c) ** 2
        d = S.summary(); d.update(p2_exact=str(S.p2), C4_exact=str(S.C4), M1_upper=str(S.M1), EU1_exact=str(S.EU1), EU3_exact=str(S.EU3), EU4_exact=str(S.EU4),
                                  Vtop=float(Vtop), tKK_at_delta055=float(S.tKK(dtop)), e1_over_V_at_delta055=float(S.e1(dtop, s0q) / Vtop), s0_used=float(s0q))
        out['legendre'][name] = d
        print('%-5s c %-7s deg %3d p2 %.6f C4 %.2f |M|_1 <= %.6f  E|U| %.6f E|U|^3 %.3e E U^4 %.3e | at delta=.055: t_KK %.4g e1/V %.4f' % (
            name, str(c), d['deg'], d['p2'], d['C4'], d['M1'], d['EU1'], d['EU3'], d['EU4'], d['tKK_at_delta055'], d['e1_over_V_at_delta055']), flush=True)
    for sh in filtB_shapes(358):
        out['filtB'].append(dict(c=sh['c'], c_next=sh['c_next'], eta=sh['eta'], Vbot=float(sh['Vbot']), Vtop=float(sh['Vtop']), p2_lo=float(L(sh['p2'])), p2_hi=float(U(sh['p2'])),
                                 m4_upper=float(U(sh['m4'])), M1eff2_upper=float(U(sh['M1sq'])), Z1_lower=sh['Z1lo'], leakV_bottom_filtB=sh['leakV_bot'], Vbot_float=sh['Vbot_f']))
    print('filtB shapes c >= 358: %d; max p2 %.5f; max M1eff^2 %.5f; max leak/V at bottom (filtB, a1 I2 = .6303*.8829) %.5f' % (
        len(out['filtB']), max(r_['p2_hi'] for r_ in out['filtB']), max(r_['M1eff2_upper'] for r_ in out['filtB']), max(r_['leakV_bottom_filtB'] for r_ in out['filtB'])))
    json.dump(out, open(OUT + 'filters.json', 'w'), indent=1); print('wrote', OUT + 'filters.json', '(%.1fs)' % (time.time() - t0))
