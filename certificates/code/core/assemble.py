# Erdos Problem 170, certificate package.  Piece core: Section 8 and Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""core/assemble.py -- rigorous assembly of beta_core(V) (budA-01 (8.2), Theorem 8.1) on closed V-pieces covering [1.709e-12, V0], the
conditional asymptotic range (0, 1.709e-12] and the point V = 0.   usage: assemble.py [nsplitA] [nsplitB]   (defaults 8, 4)

Inputs (all rigorous; read from data/core/onevar.json, data/core/coupling.json, filters.py; 'mid' enclosures, lower ends for lower bounds,
upper ends for upper bounds):  H1/H2 constants 2.1528, 22.6, 2.7 (ref2-01 (b), COMPUTER-CHECKED); H3-H7 (onevar); H9, I2 (coupling); filter
functionals (filters.py).  Every V-dependent quantity is a ball over the piece [vlo, vhi]; every bound below is valid for every V in the
piece (t_KK, e1 increasing in delta: evaluated at a rational delta_hi >= delta(vhi); leak/V <= a1+ I2 L/vlo with L >= sup of the leak
functional over the leak subrange containing the piece).

Normalised form of (8.2), divided by V (r' := r_c - fl, N(a) = M[V^1/2 nell + a V^1/2 nA + a^2 n2], M^2 -> M1eff^2 = sum eta_i |M_i|_1^2):
  beta_core >= Main/V + KK/V + LS0/V - Leak/V + c0/V + min_{+,-} [ - (c1/V)_-^2 V / (4 c2') ],
  c0/V = -M1eff^2 nell^2/(4r'),  c2' := c2 + min(0,c3) amax + c4 amax^2 > 0  (a = |alpha'| in [0, amax]; c4 <= 0).
"""
import sys, os, json, math, time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from filters import *

ctx.prec = 200

def qd(s):
    f = Fraction(s); return fmpq(f.numerator, f.denominator)

def qf(x):
    n, d = float(x).as_integer_ratio(); return fmpq(n, d)

def zb(u):
    """ball [0, u] (exact lower end 0), u >= 0"""
    return arb(0).union(arb(U(arb(u)))).nonnegative_part()

def ssqrt(x):
    x = arb(x)
    return x.sqrt() if L(x) > 0 else zb(U(x).sqrt())

OV = json.load(open(OUT + 'onevar.json')); CP = json.load(open(OUT + 'coupling.json'))
def B_(D, k): return arb(D[k]['mid'])
def lo(D, k): return L(B_(D, k))
def hi(D, k): return U(B_(D, k))

# ------------------------------------------------------------------------------------------------ constants
AQ, BQ, CTH = arb(qd('2.1528')), arb(qd('22.6')), arb(qd('2.7'))                  # H1, H2 (ref2-01 (b))
kap, l0, lam, cc, th = arb(fmpq(13, 10)), arb(fmpq(11, 200)), arb(4), arb(fmpq(1, 20)), arb(fmpq(19, 20))
a1p, a1m = arb(qd('.630288')), arb(qd('.621922'))                                  # spec 1 (product box)
amp, amm = arb(qd('.006212')), arb(qd('.004679'))                                  # alpha' in [-.004679, .006212]
rc = arb(qd('.0158'))                                                              # r_c = r_ell + r_alpha (spec 3)
beta, beta0, Xb, wbb2, Vt, bb = (B_(OV, 'const ' + k) for k in ('beta', 'beta0', 'Xb', 'wbbeta2', 'Vt', 'b'))
omFp_lo, omFn_lo = lo(OV, 'const omF_pos_lo'), lo(OV, 'const omF_neg_lo')
omFp_hi, omFn_hi = hi(OV, 'const omF_pos_hi'), hi(OV, 'const omF_neg_hi')
FPPmin, FPPmax = lo(OV, "Fp'' min |s|<=.16"), hi(OV, "Fp'' max |s|<=.16")
YPHImin, YPHImax = lo(OV, "Yphi'' min |s|<=.16"), hi(OV, "Yphi'' max |s|<=.16")
YSIGlo, YSIGhi = lo(OV, 'Ysig/s^2 lower (0,.16]'), hi(OV, 'Ysig/s^2 upper (0,.16]')
HClo, HChi = lo(OV, 'Hc/s^2 lower (0,.16]'), hi(OV, 'Hc/s^2 upper (0,.16]')
PCRhi = hi(OV, '(Pc-p(b+)s)/s^2 upper (0,.16]')
Ymax = hi(OV, 'max|Y| on [b,.2102]')
def d2b(k, Lk, side, m):
    key = ("%s'' on (0,%s] %s" if side == '+' else "%s'' on [-%s,0) %s") % (k, Lk, m)
    return lo(OV, key) if m == 'min' else hi(OV, key)
Wp_pmax, Wp_mmax = d2b('Wp', '0.16', '+', 'max'), d2b('Wp', '0.16', '-', 'max')
AXY_pmin, AXY_mmin = d2b('AXY', '0.16', '+', 'min'), d2b('AXY', '0.16', '-', 'min')
Yp_pmin, Yp_mmin, Yp_pmax, Yp_mmax = (d2b('Yp', '0.16', s_, m) for s_, m in (('+', 'min'), ('-', 'min'), ('+', 'max'), ('-', 'max')))
Gs_pmin, Gs_mmin = d2b('Gs', '0.11', '+', 'min'), d2b('Gs', '0.11', '-', 'min')
PPmax = d2b('PP', '0.11', '+', 'max').max(d2b('PP', '0.11', '-', 'max'))
Ypop_pmin, Ypop_mmin, Ypop_pmax, Ypop_mmax = (d2b('Ypop', '0.11', s_, m) for s_, m in (('+', 'min'), ('-', 'min'), ('+', 'max'), ('-', 'max')))
YPP = B_(OV, '<Y,p+pop> (certified, transfer T2)')
JYP = B_(OV, "theory: Yp' jump = -Y(b+)p(b+)"); assert L(JYP) > 0                 # dropped in B3- (positive), used in B3+
gh1, gh2 = hi(OV, "gh1 = h'(b+) (upper end)"), hi(OV, 'gh2')
gp0, gp1 = hi(OV, 'gp0 = p(b+) (upper end)'), hi(OV, 'gp1')
hmax = hi(OV, 'hmax = max (h + 1553/250000 p) on [b,.2102]')
pmax, W21 = hi(OV, 'pmax = max p on [b,b+.11]'), hi(OV, 'W21 = max w on [b,.2102]')
s1, z1 = hi(OV, "s1 = max (S_h p)' on [b-.11,b]"), hi(OV, "z1 = max zeta^' on [b-.11,b]")
assert lo(OV, 'min p on [b,.37]') > 0 and lo(OV, "(S_h p)' on [b-.11,b] min") > 0 and lo(OV, "zeta^' on [b-.11,b] min") > 0
Hell, HA, Hr = hi(CP, 'H*_ell = sup_u |H_u|_{L2(I)}'), hi(CP, "H*_A = sup_u |Z1''(.+u)/sqrt(Lam)|"), hi(CP, "H*_r = sup_u |sqrt(Lam) X''(.+u)|")
Pst, Yst = hi(CP, 'P* <= sum'), hi(CP, 'Y* <= sum')
sJw_ell, sJw_A, sJw_r = hi(CP, 'sum |J| w (ell)'), hi(CP, 'sum |J| w (psi_A)'), hi(CP, 'sum |J| w (rho_r)')
ceps, I2 = hi(CP, 'c_eps = (2/3)^(1/2) 2^(-1/4)'), hi(CP, 'I2 (max over corners, upper end used)')
NCELL = CP.get('ncell')
# combined coefficients (each filter quantity appears once)
kA_lo = (omFp_lo + omFn_lo) / 2 + YSIGlo / 2 - beta0 * HChi / 2                    # E(1-F)(T'): T' symmetric -> mean of the two sides
kA_hi = (omFp_hi + omFn_hi) / 2 + YSIGhi / 2 - beta0 * HClo / 2
kB_ET2 = -(Wp_pmax + Wp_mmax) / 4 + (AXY_pmin + AXY_mmin) / 4 - beta0 * PCRhi / 2
kB_s2 = -PPmax / 4 + (Gs_pmin + Gs_mmin) / 4
kB3lo_ET2, kB3lo_s2 = (Yp_pmin + Yp_mmin) / 4, (Ypop_pmin + Ypop_mmin) / 4
kB3hi_ET2, kB3hi_s2 = (Yp_pmax + Yp_mmax) / 4, (Ypop_pmax + Ypop_mmax) / 4
fl_coef = a1p * lam ** 2 / 4 * (lam * cc / 2).cosh()                              # fl = fl_coef V (Prop 7.1)
nJ_ell = sJw_ell * ceps; nH_A = HA + Hr; nJ_A = (sJw_A + sJw_r) * ceps; n2 = Pst + Yst
xstar = (amm * U(beta0) / omFp_lo).sqrt(); s0q = rat_down(L(bb) - cc - U(xstar), 9)    # s0 <= b - c - x* (Prop 6.3)

def acost(c1, c2, c3, c4, amax, vhi):
    """upper bound of -min_{0<=a<=amax} [c1 a + (c2 + c3 a + c4 a^2) a^2/V] for V <= vhi (c1 normalised by V, c2..c4 not)"""
    c2l = L(L(c2) + L(c3).min(arb(0)) * amax + L(c4) * amax ** 2)
    assert c2l > 0, 'c2 prime not positive'
    t = (-L(c1)).max(arb(0))
    return U(t ** 2 * vhi / (4 * c2l)), c2l, t

def evaluate(Vb, vhi, sqV, qV, s2V, s4V, EA1, EA3V, tKK, e1V, M1sq, leakV):
    """lower bound of beta_core(V) for all V in the ball Vb (vhi = exact upper end). Returns dict of terms (balls) and total (lower bound)"""
    s2 = s2V * Vb; EA3 = EA3V * Vb
    ET2 = s2 + 2 * Vb; ET2V = s2V + 2
    ET3V = EA3V + 6 * EA1 + 2 * cc
    ET4V = s4V + 12 * s2 + 2 * cc ** 2
    T = {}
    T['main'] = AQ - BQ * (s2 + cc ** 2 / 6) - wbb2 * (s2V + CTH * s4V)                      # Prop 3.1 (3.2)
    T['KK'] = -a1p ** 2 * W21 * tKK                                                          # Prop 3.2
    T['LS0'] = -kap * beta * l0 * (gh1 * ET3V / 12 + gh2 * ET4V / 24) - kap * a1p ** 2 * l0 * hmax * tKK   # Prop 4.1
    T['leak'] = -leakV                                                                        # Prop 7.1
    LSp = -kap * beta * l0 * (gp0 * ET2V / 4 + gp1 * ET3V / 12)
    y5 = Ymax * a1p ** 2 * tKK
    A1lo = kA_lo * ET2V + (FPPmin - YPHImax) - y5                                            # Prop 5.1 (/V)
    A1hi = kA_hi * ET2V + (FPPmax - YPHImin) + y5
    B0lo = -Vt + kB_ET2 * ET2 + kB_s2 * s2                                                   # Prop 5.2
    B3lo = YPP + kB3lo_ET2 * ET2 + kB3lo_s2 * s2                                             # Prop 5.3
    B3hi = YPP + JYP * ssqrt(ET2) / 2 + kB3hi_ET2 * ET2 + kB3hi_s2 * s2
    psi1 = -z1 * (gh1 * EA3V / 12 + gh2 * s4V / 24)                                          # Prop 6.2(b) (/V)
    psi2 = -z1 * (gp0 * s2 / 4 + gp1 * EA3 / 12)
    Pi = beta0 / a1m * e1V + kap * Xb * l0 * (gh1 * ET2V / 4 + gh2 * ET3V / 6) + kap * l0 * s1 * (gh1 * EA3V / 12 + gh2 * s4V / 24)   # Prop 6.3 (/V)
    rp = rc - fl_coef * Vb; assert L(rp) > 0
    nell = Hell * sqV + nJ_ell * qV
    nA = nH_A * sqV + nJ_A * qV
    T['ell'] = -M1sq * nell ** 2 / (4 * rp)                                                 # c0/V
    x1 = -M1sq * nell * nA / (2 * rp)
    x2 = -M1sq * (Vb * nA ** 2 + 2 * sqV * nell * n2) / (4 * rp)
    x3 = -M1sq * sqV * nA * n2 / (2 * rp)
    c4 = -M1sq * n2 ** 2 / (4 * rp)
    cp, c2p, tp = acost(A1lo + LSp + psi1 + x1, B0lo + psi2 + x2, B3lo + x3, c4, amp, vhi)
    cm, c2m, tm = acost(-A1hi - Pi - z1 * s2V / (4 * a1m) + x1, B0lo - pmax * z1 * s2 / 4 + x2, -B3hi + x3, c4, amm, vhi)
    T['alpha'] = -arb(cp.max(cm))
    tot = L(T['main']) + L(T['KK']) + L(T['LS0']) + L(T['leak']) + L(T['ell']) + L(T['alpha'])
    aux = dict(A1lo=A1lo, A1hi=A1hi, B0lo=B0lo, B3lo=B3lo, B3hi=B3hi, c2p=c2p, c2m=c2m, c1p_neg=tp, c1m_neg=tm, Pi=Pi, rp=rp)
    return T, L(arb(tot)), aux

def fl_(x): return float(arb(x).mid())

def piece_rec(shape, vlo, vhi, T, tot, extra=None):
    terms = {k: float(L(v)) for k, v in T.items()}
    bind = min(terms, key=lambda k: terms[k] if k != 'main' else 1e9)
    r_ = dict(shape=shape, vlo=float(vlo), vhi=float(vhi), beta_core=float(tot), binding=bind, **{k + '/V': v for k, v in terms.items()})
    if extra: r_.update(extra)
    return r_

def geo_points(a, b_, n):
    pts = [a]
    for k in range(1, n):
        pts.append(qf(float(a) * (float(b_) / float(a)) ** (k / n)))
    pts.append(b_); assert all(x < y for x, y in zip(pts[:-1], pts[1:])); return pts

# ------------------------------------------------------------------------------------------------ Legendre shapes
def run_legendre(nsplit=8, log=print):
    shapes = {}
    for name, fn, c, cf, rng in LEGENDRE:
        shapes[name] = Legendre(name, fn, c, cf)
    cv = lambda nm: [(qf(s_['V1']), qf(s_['V2']), s_['sup_cert']) for s_ in shapes[nm].cert['leak']]
    # ranges (exact rationals); junctions at the certified float endpoints of filtA so that the union has no gap
    top = min(qd('1.63e-5'), cv('A')[-1][1]); assert top >= qd('1.6220e-5')                # spec 1: V <= 1.6220e-5
    R = {'A': (cv('A')[0][0], top), 'B': (cv('B')[0][0], cv('A')[0][0]), 'C': (cv('C')[0][0], cv('B')[0][0]),
         'G43': (cv('G80c')[-1][1], cv('C')[0][0]), 'G80c': (V_s(), cv('G80c')[-1][1])}
    rows = []
    for name, fn, c, cf, rng in LEGENDRE:
        S = shapes[name]; Ra, Rb = R[name]; subs = cv(name)
        # coverage of [Ra, Rb] by the certified leak subranges (closed, consecutive)
        cov = [(max(a, Ra), min(b_, Rb), sc) for a, b_, sc in subs if min(b_, Rb) > max(a, Ra)]
        assert cov[0][0] == Ra and cov[-1][1] == Rb and all(cov[i][1] >= cov[i + 1][0] for i in range(len(cov) - 1)), 'leak cover ' + name
        s2V = arb(S.p2) / th; C4 = arb(S.C4); M1sq = arb(S.M1) ** 2
        kE1 = arb(S.c) / th.sqrt() * arb(S.EU1); kE3 = arb(S.c) ** 3 / th ** fmpq(3, 2) * arb(S.EU3)
        for a, b_, sc in cov:
            pts = geo_points(a, b_, nsplit)
            for vlo, vhi in zip(pts[:-1], pts[1:]):
                Vb = arb(vlo).union(arb(vhi)); sqV = Vb.sqrt(); qV = sqV.sqrt()
                dq = rat_up(arb(S.c) * (arb(vhi) / th).sqrt(), 12)
                assert U(arb(S.c) * (arb(vhi) / th).sqrt()) <= arb(fmpq(11, 200)), 'delta > .055'        # H9 constants are for delta <= .055
                tKK = S.tKK(dq); e1 = S.e1(dq, s0q)
                leakV = a1p * I2 * arb(qf(sc)) / arb(vlo)
                T, tot, aux = evaluate(Vb, arb(vhi), sqV, qV, s2V, C4 * Vb, kE1 * sqV, kE3 * sqV, zb(arb(tKK)), zb(arb(e1) / arb(vlo)), M1sq, zb(leakV))
                rows.append(piece_rec(name, vlo, vhi, T, tot, dict(delta_hi=float(dq), tKK=float(tKK), e1V=float(arb(e1) / arb(vlo)), leakV=fl_(U(leakV)), c2p=float(aux['c2p']), c2m=float(aux['c2m']))))
        rr = [r_ for r_ in rows if r_['shape'] == name]; w = min(rr, key=lambda r_: r_['beta_core'])
        log('%-5s V in [%.5g, %.5g] (%d pieces): min beta_core %.5f at [%.4g,%.4g]  (main %.4f KK %.5f LS0 %.4f leak %.4f ell %.4f alpha %.5f) |M|_1 %.5f' % (
            name, float(Ra), float(Rb), len(rr), w['beta_core'], w['vlo'], w['vhi'], w['main/V'], w['KK/V'], w['LS0/V'], w['leak/V'], w['ell/V'], w['alpha/V'], float(S.M1)))
    return rows, {k: (float(a), float(b_)) for k, (a, b_) in R.items()}, {k: S.summary() for k, S in shapes.items()}

# ------------------------------------------------------------------------------------------------ filtB shapes (c >= 358)
FB_SAFETY = arb(fmpq(101, 100))       # floating-point safety factor on filtB's double-precision analytic leak bound
def run_filtB(nsplit=4, log=print):
    rows = []; info = []
    resc = a1p * I2 / (arb(qd('.6303')) * arb(qd('.8829'))); assert U(resc) < 1
    tk = 1 / ((L(bb) - arb(fmpq(11, 100))) ** 2 * (L(bb) - arb(fmpq(1, 10))) ** 4)      # t_KK <= tk s4 (|S| <= .11, Markov)
    ke = arb(27) / (512 * arb(s0q) ** 3)                                                   # e1 <= ke s4 (one-sided)
    prev_top = None
    for sh in filtB_shapes(358):
        Vtop, Vbot = sh['Vtop'], sh['Vbot']
        if prev_top is not None: assert Vtop == prev_top
        prev_top = Vbot
        s2V = sh['p2'] / th; m4 = sh['m4']; M1sq = sh['M1sq']
        leak_bot = arb(sh['leakV_bot']) * arb(qf(sh['Vbot_f'])) * resc * FB_SAFETY         # a1+ I2 L (L: sup over the interval); /V later
        pts = geo_points(Vbot, Vtop, nsplit); rr = []
        for vlo, vhi in zip(pts[:-1], pts[1:]):
            Vb = arb(vlo).union(arb(vhi)); sqV = Vb.sqrt(); qV = sqV.sqrt()
            s4V = zb(U(m4) / th ** 2 * arb(vhi))                                              # s4/V = (V/theta^2) m4
            s4hi = U(s4V) * arb(vhi)
            EA1 = zb(ssqrt(U(s2V) * arb(vhi)))                                               # E|S| <= sqrt(s2)
            EA3V = zb(ssqrt(U(s2V) * U(s4V)))                                                # E|S|^3/V <= sqrt(s2 s4)/V
            tKK = zb(tk * s4hi); e1V = zb(ke * U(s4V))
            leakV = zb(leak_bot / arb(vlo))
            T, tot, aux = evaluate(Vb, arb(vhi), sqV, qV, s2V, s4V, EA1, EA3V, tKK, e1V, M1sq, leakV)
            rec = piece_rec('filtB c=%d' % sh['c'], vlo, vhi, T, tot, dict(c=sh['c'], eta=sh['eta'], tKK=fl_(U(tKK)), e1V=fl_(U(e1V)), leakV=fl_(U(leakV)), M1sq=fl_(U(M1sq)), p2_hi=fl_(U(sh['p2'])), c2p=float(aux['c2p']), c2m=float(aux['c2m'])))
            rows.append(rec); rr.append(rec)
        w = min(rr, key=lambda r_: r_['beta_core'])
        info.append(dict(c=sh['c'], Vbot=float(Vbot), Vtop=float(Vtop), min=w['beta_core'], binding=w['binding'], leak=w['leak/V']))
        log('filtB c=%-6d V in [%.4g, %.4g]: min beta_core %.5f (main %.4f LS0 %.4f leak %.5f ell %.2e alpha %.2e) M1eff^2 %.5f p2<=%.4f' % (
            sh['c'], float(Vbot), float(Vtop), w['beta_core'], w['main/V'], w['LS0/V'], w['leak/V'], w['ell/V'], w['alpha/V'], fl_(U(M1sq)), fl_(U(sh['p2']))))
    return rows, info

# ------------------------------------------------------------------------------------------------ asymptotic range (conditional) and V = 0
V_ASYM = TH * (fmpq(55, 1000) / 41002) ** 2

def run_asym(p2hi, sig4, ellV, m1sq, p2lo=0, vhi=V_ASYM, label=''):
    """Needs: E S^2 = p2 V/theta with p2 in [p2lo, p2hi]; s4/V <= sig4; |S| <= .11 a.s. (delta <= .055), S symmetric; leak/V <= ellV;
    sum eta_i |M_i|_1^2 <= m1sq; components with int M_i = 1 supported in [-delta, delta]."""
    vhi = arb(vhi); Vb = zb(vhi); sqV = zb(ssqrt(vhi)); qV = zb(ssqrt(ssqrt(vhi)))
    s2V = (arb(p2lo) / th).union(arb(p2hi) / th); s4V = zb(arb(sig4))
    tk = 1 / ((L(bb) - arb(fmpq(11, 100))) ** 2 * (L(bb) - arb(fmpq(1, 10))) ** 4); ke = arb(27) / (512 * arb(s0q) ** 3)
    EA1 = zb(ssqrt(U(s2V) * vhi)); EA3V = zb(ssqrt(U(s2V) * U(s4V)))
    T, tot, aux = evaluate(Vb, vhi, sqV, qV, s2V, s4V, EA1, EA3V, zb(tk * U(s4V) * vhi), zb(ke * U(s4V)), zb(arb(m1sq)), zb(arb(ellV)))
    return piece_rec('asym' + label, 0, float(vhi), T, tot, dict(p2hi=float(p2hi), sig4=float(sig4), leakV=float(ellV), M1sq=float(m1sq)))

def check_V0():
    """V = 0, M = delta_0: E_core = al'^2 [B0(0) + al' B3(0) - al'^2 N2^2/(4 r_c)] (all V-terms vanish; N_ell = N_A = N_r = 0)"""
    B00 = -Vt; B30 = YPP; N2 = n2
    plus = B00 + amp * B30 - amp ** 2 * N2 ** 2 / (4 * rc)          # al' in (0, amp]: B3(0) < 0
    minus = B00 - amm ** 2 * N2 ** 2 / (4 * rc)                      # al' in [-amm, 0): al' B3(0) = |al'| 12.75 >= 0
    assert L(B30) < 0 and L(plus) > 0 and L(minus) > 0
    return dict(B0_0=float(L(B00)), B3_0=fl_(B30), N2=float(U(N2)), bracket_plus_min=float(L(plus)), bracket_minus_min=float(L(minus)))

if __name__ == '__main__':
    t0 = time.time(); nA = int(sys.argv[1]) if len(sys.argv) > 1 else 8; nB = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    print('constants: kA in [%s, %s], kB_ET2 %s, kB_s2 %s, B3lo coefs %s %s, fl/V %s, x* %s, s0 >= %s, I2 %s, ncell %s' % (
        L(kA_lo).str(8), U(kA_hi).str(8), arb(kB_ET2).str(8), arb(kB_s2).str(8), arb(kB3lo_ET2).str(6), arb(kB3lo_s2).str(6), U(fl_coef).str(8),
        U(xstar).str(8), float(s0q), float(I2), NCELL), flush=True)
    rowsL, R, summ = run_legendre(nA)
    rowsB, infoB = run_filtB(nB)
    # coverage check of the whole range [V_ASYM, top] by the pieces (exact endpoints were asserted inside); here as floats for the report
    allr = sorted(rowsL + rowsB, key=lambda r_: r_['vlo'])
    gaps = [(a['vhi'], b_['vlo']) for a, b_ in zip(allr[:-1], allr[1:]) if b_['vlo'] > a['vhi'] * (1 + 1e-15)]
    assert not gaps, gaps
    print('cover: [%.6g, %.6g], %d pieces, no gap' % (allr[0]['vlo'], allr[-1]['vhi'], len(allr)))
    asy = []
    # (i) the constants filtB-01 section 5-6 PROVES for the shapes of the family with c >= 41002 (p2 <= 11.54, s4/V <= 1e-4, leak/V < 1e-6);
    #     M1eff^2 from |M1|_1 <= 1.07407/Z1, Z1 >= 1 - 49.26/c1^2 - 67.1/c1^3 at c1 = 20501
    z1lo = 1 - fmpq(4926, 100) / fmpq(20501) ** 2 - fmpq(671, 10) / fmpq(20501) ** 3; m1 = (arb(fmpq(107407, 100000)) / arb(z1lo)) ** 2
    asy.append(run_asym(qd('11.54'), qd('1e-4'), qd('1e-6'), U(m1), label=' (filtB-01 constants)'))
    for p2h, s4, lk, m in (('11.6', '1e-3', '.02', '1.2'), ('12', '1e-2', '.05', '1.5'), ('12.5', '1e-2', '.1', '2'), ('13', '1e-2', '.05', '2')):
        asy.append(run_asym(qd(p2h), qd(s4), qd(lk), qd(m), label=' (assumed)'))
    for a in asy:
        print('asym (0, %.4g]: p2<=%g s4/V<=%g leak/V<=%g M1eff^2<=%g -> beta_core >= %.5f  (main %.4f LS0 %.4f leak %.4f ell %.1e alpha %.1e)' % (
            a['vhi'], a['p2hi'], a['sig4'], a['leakV'], a['M1sq'], a['beta_core'], a['main/V'], a['LS0/V'], a['leak/V'], a['ell/V'], a['alpha/V']))
    # weakest constants: largest p2 bound (2 decimals, rigorous evaluation at the reported value) such that beta_core >= target
    thr = []
    for s4, lk, m in (('1e-4', '0', '1.2'), ('1e-3', '.02', '1.5'), ('1e-2', '.05', '2'), ('1e-2', '.1', '2')):
        for target in ('.00114', '.05'):
            lo_, hi_ = 1100, 1400                                   # p2 in hundredths
            while hi_ - lo_ > 1:
                mid = (lo_ + hi_) // 2
                if run_asym(fmpq(mid, 100), qd(s4), qd(lk), qd(m))['beta_core'] >= float(qd(target)): lo_ = mid
                else: hi_ = mid
            a = run_asym(fmpq(lo_, 100), qd(s4), qd(lk), qd(m)); assert a['beta_core'] >= float(qd(target))
            thr.append(dict(sig4=float(qd(s4)), leakV=float(qd(lk)), M1sq=float(qd(m)), target=float(qd(target)), p2_max=lo_ / 100, beta_core_at_p2max=a['beta_core']))
            print('asym needs: s4/V <= %s, leak/V <= %s, M1eff^2 <= %s, p2 <= %.2f  =>  beta_core >= %.5f (target %s)' % (s4, lk, m, lo_ / 100, a['beta_core'], target))
    v0 = check_V0(); print('V = 0:', v0)
    # summary per range
    table = []
    for nm in ('A', 'B', 'C', 'G43', 'G80c'):
        rr = [r_ for r_ in rowsL if r_['shape'] == nm]; w = min(rr, key=lambda r_: r_['beta_core'])
        table.append(dict(filter=nm, Vlo=R[nm][0], Vhi=R[nm][1], min_beta_core=w['beta_core'], at=(w['vlo'], w['vhi']), binding=w['binding'],
                          terms={k: w[k] for k in w if k.endswith('/V')}))
    rB = rowsB; w = min(rB, key=lambda r_: r_['beta_core'])
    table.append(dict(filter='filtB c=358..34168', Vlo=min(r_['vlo'] for r_ in rB), Vhi=max(r_['vhi'] for r_ in rB), min_beta_core=w['beta_core'],
                      at=(w['vlo'], w['vhi']), binding=w['binding'], shape=w['shape'], terms={k: w[k] for k in w if k.endswith('/V')}))
    print('\n| filter | V-range | certified min beta_core | at | binding term (value/V) |')
    for t in table:
        print('| %s | [%.4g, %.4g] | %.4f | [%.3g, %.3g] | %s (%.4f) |' % (t['filter'], t['Vlo'], t['Vhi'], t['min_beta_core'], t['at'][0], t['at'][1], t['binding'], t['terms'][t['binding'] + '/V']))
    gmin = min(t['min_beta_core'] for t in table)
    print('min over [%.4g, %.4g]: %.5f ;  beta_core - 5.70*2e-4 >= %.5f' % (allr[0]['vlo'], allr[-1]['vhi'], gmin, gmin - 5.70 * 2e-4))
    out = dict(table=table, global_min=gmin, filtB=infoB, asym=asy, asym_thresholds=thr, V0=v0, ranges=R, shapes=summ, pieces=allr,
               constants=dict(kA_lo=float(L(kA_lo)), kA_hi=float(U(kA_hi)), kB_ET2=float(L(kB_ET2)), kB_s2=float(L(kB_s2)), fl_coef=float(U(fl_coef)),
                              xstar=float(U(xstar)), s0=float(s0q), I2=float(I2), n2=float(U(n2)), nJ_ell=float(U(nJ_ell)), nJ_A=float(U(nJ_A)), nH_A=float(U(nH_A)), ncell=NCELL,
                              FB_SAFETY=1.01), nsplit=(nA, nB), time=time.time() - t0)
    json.dump(out, open(OUT + 'assembly.json', 'w'), indent=1)
    print('wrote', OUT + 'assembly.json', '(%.1fs)' % (time.time() - t0))
