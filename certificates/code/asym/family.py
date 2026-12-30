# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""family.py -- (F2), (F3), (F4) and the interface constants of the asymptotic family (filtB continuous family, delta = .055),
for every c >= c0.  COMPUTER-CHECKED: closed-form bounds of [asym-01] section 5 evaluated in arb; each bound is a monotone
function of c (decreasing unless listed as growing in the note, where the formula is given), so its value at c0 holds for all c >= c0.
Family (unit coordinates, Om = c/.055, V = .95 (.055/c)^2, lam = .22/c):
   M1 = m(x) w(2x/c)/Z1 (supp [-c/2, c/2]),  M2 = Fej(x) (1 - x^2/c^2)^2_+ / Z2 (supp [-c, c]),  eta = 5 c^-1.5,
   K = (1-eta) M1*M1 + eta M2*M2.
The sharp values (sharp.py: acb.integral and the closed-form leak majorant) at c0 and at the junction c = 41002 are added as a check
of the closed forms (COMPUTER-CHECKED at those two values of c only).
usage: family.py c0     writes data/asym/family_c<c0>.json"""
import sys, json, math
from fractions import Fraction as Fr
sys.path.insert(0, 'code/asym')
import core
from core import arb, up, lo, A_
from regionA import z1_bounds
C = json.load(open('data/asym/consts.json'))
X = C['X']; EX = arb(C['E_X']); mu = [arb(v) for v in C['mu_abs']]
PI = core.PI; TH = arb('0.95'); ST = TH.sqrt(); KE = ST.cos()**2
A1, I2 = arb('0.6303'), arb('0.8833')          # a1 <= .6303 (box B, round2-spec), I2 <= .8833 (round2-spec 2)
A1I2 = A1 * I2
WB, BETA = arb('0.16192849'), arb('1.91897059')
def interval_max(poly, n=4000, factor=None):
    """rigorous upper bound of max_{[0,1]} poly(s) (* factor(s) if given), by subdivision"""
    best = -math.inf
    for i in range(n):
        b = arb(2 * i + 1) / (2 * n) + arb(0, math.nextafter(1.0 / (2 * n), math.inf))
        v = arb(0)
        for cf in reversed(poly): v = v * b + A_(cf)
        if factor is not None: v = v * factor(b)
        best = max(best, up(v))
    return best
LAM = interval_max(core.QF)                                     # max q on [0,1]  (= q(1) = 41.127)
FMAX = interval_max(core.QF, factor=lambda b: (1 - b)**3)       # max f on [0,1]  (= f(0) = 1)
INTF = A_(sum(core.F[i] / (i + 1) for i in range(len(core.F))))  # int_0^1 f (exact)
assert core.A_lower_scaled(X) > 0                                # A > 0 on [X, inf): used to drop D_A in the p21 bound
def bounds(c):
    c = arb(c); c1 = c / 2
    Z1lo, Z1hi, epsZ = z1_bounds(float(c.mid()), C); Z1lo = arb(Z1lo); Z1hi = arb(Z1hi)
    Z2lo = 1 - 12 / (PI * c); Z2hi = arb(1)
    eta = 5 / c**arb('1.5')
    b0 = core.beta(0, X); b1 = core.beta(1, X)
    lnr = (c / (2 * X)).log()
    DB = 2 / PI / c**2 * (12 * b0 + (2 * b0 + b1) * (12 * lnr + 2) + 24 * b0 * lnr)
    x2mW = arb('5.76') + 12 * mu[4] / c**2 + DB                  # >= int x^2 m W  (A-part dropped: A > 0 on [X, inf))
    p21 = 2 * x2mW / Z1lo
    w2c = arb(40) / c**3                                         # |w2hat(c)| <= 40/c^3
    p22 = 2 / (PI * Z2lo) * (16 * c / 15 + c * w2c)
    p2 = (1 - eta) * p21 + eta * p22
    # fourth moments (unit coordinates)
    mu2_1 = x2mW / Z1lo; mu4_1 = (mu[4] + EX * (c - 2 * X)) / Z1lo   # int_{|x|<=c/2} x^4 |m| <= mu4(X) + 2 E_X (c/2 - X)
    mu2_2 = p22 / 2
    mu4_2 = (16 * c**3 / 105 + arb('47.2')) / (PI * Z2lo)           # |int t^2 (1-t^2)^2 cos(ct) dt| <= 47.2/c^3
    m4 = (1 - eta) * (2 * mu4_1 + 6 * mu2_1**2) + eta * (2 * mu4_2 + 6 * mu2_2**2)
    V = TH * (arb('0.055') / c)**2
    F3a = arb('0.5') * WB * BETA * arb('2.7') * (V / TH)**2 * m4 / V           # .5 w(b) beta 2.7 E S^4 / V  (physical E S^4 = (V/th)^2 m4)
    F3b = eta * p22 * (V / TH) / arb('0.0602')**2                              # P(|S| >= .0602) <= eta E_{K2} S^2/.0602^2 (K1 part lives on |S| <= .055)
    # leak (F4): L1 <= cos^2 sqrt(th) U1^2 (U1: z-uniform bound of |M1^|), L2 <= g2 max(three z-ranges) ([asym-01] 5.4)
    t0 = (arb(278) * 35 / 32)**arb('0.25')
    U1 = arb('0.055').exp() / (2 * PI * Z1lo * c1**3) * (arb(LAM) * (arb(8) / 35 * t0**4 + 278 * (2 * c1 / t0).log()) + 278 * INTF)
    L1 = KE * U1**2
    t1 = (arb(40) * 15 / 16)**(arb(1) / 3)
    I0 = arb(8) / 15 * t1**2 + 40 / t1
    g2 = (arb('0.11').exp() / (2 * PI * Z2lo))**2
    L2a = ST * t1 * (I0 + 10 / c)**2 / c**3                       # a = c(z-1) <= t1
    L2b = ST * (1600 / t1 + 900 / c) / c**3                        # t1 <= a <= c
    L2c = KE * (arb(50) / c**2)**2                                 # a >= c
    L2 = g2 * max(up(L2a), up(L2b), up(L2c))
    leak = A1I2 * ((1 - eta) * L1 + eta * L2)
    # interface constants (unit coordinates)
    C0, C1, C2 = arb(C['C0']), arb(C['C1']), arb(C['C2'])
    a1 = C0 / Z1lo
    TM1A = {r0: 2 * arb(C['E_more'][str(r0)]) / (3 * Z1lo) for r0 in (20, 50, 100)}
    out = dict(c=float(c.mid()), V=up(V), eta=up(eta), Z1=[lo(Z1lo), up(Z1hi)], Z2=[lo(Z2lo), 1.0],
               p21=up(p21), p22=up(p22), eta_p22=up(eta * p22), p2=up(p2),
               mu2_1=up(mu2_1), mu4_1abs=up(mu4_1), mu2_2=up(mu2_2), mu4_2=up(mu4_2), ES4_unit=up(m4),
               F3a_budget_term=up(F3a), F3b_tail=up(F3b),
               L1=up(L1), L2=up(L2), leak_sup=up((1 - eta) * L1 + eta * L2), leak_over_V=up(leak / V),
               M1_abs1=up(a1), M2_abs1=1.0, M_abs1=up((1 - eta) * a1 + eta),
               M1_absx=up(C1 / Z1lo), M2_absx=up(2 / (PI * Z2lo) * (c.log() + arb('0.5773') + 1 / c + 2 / c**2)),   # Cin(c) = gamma + ln c - Ci(c), |Ci(c)| <= 1/c + 1/c^2
               M1_x2abs=up(C2 / Z1lo), M2_x2abs=up(mu2_2),
               EabsS=up(p2.sqrt()), EabsS3=up((p2 * m4).sqrt()), ES4=up(m4), C4_ES4_over_V2=up(m4 / TH**2),
               sup_M1=up(arb(C['m0']) / Z1lo), sup_M2=up(1 / (2 * PI * Z2lo)),
               edge_jump_M1ppp=up(6144 * EX / (c**7 * Z1lo)), edge_jump_M2pp=up(16 / (PI * c**4 * Z2lo)),
               TM1_A3={str(r0): up(v) for r0, v in TM1A.items()}, TM2_A1=up(4 / (PI * Z2lo)),
               TK1_A3={str(r0): up(16 * a1 * v) for r0, v in TM1A.items()}, TK2_A1=up(16 / (PI * Z2lo)),
               TK1_far=up(arb(32) / 3 * EX**2 / Z1lo**2))
    out['TM_formula'] = ('T_M1(r) <= TM1_A3[r0]/r^3 for r >= r0 (r0 = 20, 50, 100), 0 for r >= c/2;  T_M2(r) <= TM2_A1/r, 0 for r >= c;  '
                         'T_M = (1-eta) T_M1 + eta T_M2')
    out['TK_formula'] = ('T_K(r) <= min(p2/r^2, ES4/r^4) (r > 0; Markov, K >= 0 by (F1));  T_K(r) <= (1-eta) TK1(r) + eta TK2(r) with '
                         'TK1(r) <= TK1_A3[r0]/r^3 (r >= 2 r0), TK1(r) <= TK1_far/(r^4 (r - c/2)^2) (r >= c/2 + 100), TK1 = 0 (r >= c), '
                         'TK2(r) <= min(TK2_A1/r, p22/r^2), TK2 = 0 (r >= 2c)')
    tk = {}
    for name, fr in (('c/4', 0.25), ('c/2', 0.5), ('0.7596c', 0.7596), ('0.9127c', 0.9127), ('c', 1.0)):
        r = c * arb(fr)
        tk1 = [up(16 * a1 * TM1A[100] / r**3)]
        if lo(r - c / 2 - 100) >= 0: tk1.append(up(out['TK1_far'] / (r**4 * (r - c / 2)**2)))
        if fr >= 1.0: tk1 = [0.0]
        tk2 = min(up(16 / (PI * Z2lo * r)), up(p22 / r**2))
        tk[name] = min(up(p2 / r**2), up(m4 / r**4), up((1 - eta) * arb(min(tk1)) + eta * arb(tk2)))
    out['TK_at'] = tk
    return out
def sharp_check(c):
    """sharp values at one c (sharp.py; COMPUTER-CHECKED at this c only)"""
    import sharp
    eta = 5 / arb(c)**arb('1.5')
    Z1 = sharp.moment1(c, 0); mu2_1 = sharp.moment1(c, 1) / Z1; mu4_1 = sharp.moment1(c, 2) / Z1
    Z2 = sharp.moment2(c, 0); mu2_2 = sharp.moment2(c, 1) / Z2; mu4_2 = sharp.moment2(c, 2) / Z2
    p2 = (1 - eta) * 2 * mu2_1 + eta * 2 * mu2_2
    m4 = (1 - eta) * (2 * mu4_1 + 6 * mu2_1**2) + eta * (2 * mu4_2 + 6 * mu2_2**2)
    (L1, _), (L2, _) = sharp.leak_sups(float(c), math.nextafter(0.22 / c, math.inf), lo(Z1), lo(Z2))
    Ls = (1 - eta) * arb(L1) + eta * arb(L2); V = TH * (arb('0.055') / c)**2
    return dict(c=c, Z1=[lo(Z1), up(Z1)], Z2=[lo(Z2), up(Z2)], p2=up(p2), ES4=up(m4), L1=L1, L2=L2, leak_sup=up(Ls),
                leak_over_V=up(A1I2 * Ls / V))
if __name__ == '__main__':
    c0 = float(sys.argv[1])
    res = dict(c0=c0, LAM_maxq=LAM, FMAX=FMAX, int_f=up(INTF), at_c0=bounds(c0), at_41002=bounds(41002.), at_1e6=bounds(1e6), at_1e9=bounds(1e9),
               sharp_at_c0=sharp_check(c0), sharp_at_41002=sharp_check(41002.))
    json.dump(res, open('data/asym/family_c%g.json' % c0, 'w'), indent=1)
    for k in ('at_c0', 'at_41002', 'at_1e6', 'sharp_at_c0', 'sharp_at_41002'):
        print(k, json.dumps(res[k]))
    print('max q <=', LAM, ' max f <=', FMAX)
