# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""interface.py -- assembles data/asym/interface.json ([asym-01] section 7) from data/asym/family_c20000.json and
data/asym/shapes.json.  No new computation: formulas (family, valid for every c >= c0 = 20000) and the per-shape values.
usage: interface.py"""
import json
fam = json.load(open('data/asym/family_c20000.json'))
sh = json.load(open('data/asym/shapes.json'))
F = {
 'Z1': 'Z1 in [1 - eps(c), 1 + eps(c)], eps(c) = (12/c^2)(13.598848276 + 2*85.095991526/100) + 16*85.095991526/(3 c^3)  (decreasing)',
 'Z2': 'Z2 in [1 - 12/(pi c), 1]',
 'eta': '5 c^-1.5',
 'p2': 'p2 <= (1-eta) p21 + eta p22, p21 <= 2 (5.76 + 12*8724.148929/c^2 + D_B(c))/Z1lo, D_B(c) = (2/pi) c^-2 [12 b0 + (2 b0 + b1)(12 ln(c/200) + 2) + 24 b0 ln(c/200)], '
       'b0 = beta_0(100), b1 = beta_1(100) (core.beta); p22 <= (2/(pi Z2lo))(16 c/15 + 40/c^2).  Decreasing in c: p2 <= 11.544913 for all c >= 20000, -> 11.52',
 'ES4': 'E S^4 (unit) <= (1-eta)(2 mu4_1 + 6 mu2_1^2) + eta (2 mu4_2 + 6 mu2_2^2), mu2_1 <= p21/2, mu4_1 <= (8724.148929 + 85.095991526 (c - 200))/Z1lo, '
        'mu2_2 <= p22/2, mu4_2 <= (16 c^3/105 + 47.2)/(pi Z2lo).  The bound GROWS like 170 c + 0.49 c^1.5',
 'EabsS': 'E|S| <= sqrt(p2)  (K >= 0)',
 'EabsS3': 'E|S|^3 <= sqrt(p2 * E S^4)  (grows)',
 'M_abs1': '|M|_1 = (1-eta) int|M1| + eta, int|M1| <= C0/Z1lo, C0 = 1.0563110745; int|M2| = 1.  <= 1.0563116 for all c >= 20000',
 'M_absx': 'int|x||M1| <= C1/Z1lo (C1 = 2.4215245185); int|x| M2 <= (2/(pi Z2lo))(ln c + 0.5773 + 1/c + 2/c^2) (grows like (2/pi) ln c)',
 'M_x2abs': 'int x^2 |M1| <= C2/Z1lo (C2 = 15.3007681059); int x^2 M2 = p22/2 (grows like 0.34 c)',
 'sup_M': 'sup|M1| <= m(0)/Z1lo = 0.16323102061/Z1lo; sup M2 = M2(0) = 1/(2 pi Z2) <= 1/(2 pi Z2lo)',
 'edge': 'M1 = 0 for |x| >= c/2, M1 in C^2(R), jump of M1\'\'\' at +-c/2 <= 6144*85.096/(c^7 Z1lo); M2 = 0 for |x| >= c, M2 in C^1(R), jump of M2\'\' at +-c <= 16/(pi c^4 Z2lo); '
         'so M(+-c) = 0 for the mixture (both components vanish at and beyond +-c)',
 'T_M': 'T_M1(r) <= (2 E_r0/(3 Z1lo))/r^3 for r >= r0, E_20 = 198.2063, E_50 = 98.5104, E_100 = 85.0960; T_M1 = 0 for r >= c/2; T_M2(r) <= (4/(pi Z2lo))/r, 0 for r >= c',
 'T_K': 'T_K(r) <= min(p2/r^2, E S^4/r^4) (r > 0); T_K(r) <= (1-eta) TK1(r) + eta TK2(r), TK1(r) <= 2 int|M1| T_M1(r/2) = TK1_A3[r0]/r^3 (r >= 2 r0), '
        'TK1(r) <= (32/3) E_100^2/(Z1lo^2 r^4 (r - c/2)^2) (r >= c/2 + 100), TK1 = 0 (r >= c), TK2(r) <= min(16/(pi Z2lo r), p22/r^2), TK2 = 0 (r >= 2c)',
 'leak': 'leak = a1 I2 sup_{z>=1} d(z) |M^(z + i lam/2)|^2 (mixture: (1-eta) L1 + eta L2); L1 <= cos^2(sqrt th) U1^2, '
         'U1 = e^.055/(2 pi Z1lo (c/2)^3) [41.127 ((8/35) t0^4 + 278 ln(c/t0)) + 278 int_0^1 f], t0 = (278*35/32)^(1/4); '
         'L2 <= (e^.11/(2 pi Z2lo))^2 max(sqrt th t1 (I0 + 10/c)^2/c^3, sqrt th (1600/t1 + 900/c)/c^3, cos^2(sqrt th) 2500/c^4), t1 = 37.5^(1/3), I0 = (8/15) t1^2 + 40/t1. '
         'leak/V decreasing in c: <= 7.459e-6 for all c >= 20000',
 'F3': '(F3a) .5 w(b) beta 2.7 E S^4_phys / V = .5 w(b) beta 2.7 V E S^4_unit/th^2 (decreasing in c); (F3b) P(|S| >= .0602) <= eta p22 V/(th .0602^2) (K1 part supported in |S| <= .055)',
}
keep = ['c', 'V', 'eta', 'Z1', 'Z2', 'p21', 'p22', 'eta_p22', 'p2', 'ES4', 'C4_ES4_over_V2', 'EabsS', 'EabsS3', 'M1_abs1', 'M2_abs1', 'M_abs1', 'M1_absx',
        'M2_absx', 'M1_x2abs', 'M2_x2abs', 'sup_M1', 'sup_M2', 'edge_jump_M1ppp', 'edge_jump_M2pp', 'TM1_A3', 'TM2_A1', 'TK1_A3', 'TK2_A1', 'TK1_far', 'TK_at',
        'L1', 'L2', 'leak_sup', 'leak_over_V', 'F3a_budget_term', 'F3b_tail']
out = dict(
    source='[asym-01] section 7 (Interface constants)',
    conventions=('unit coordinates x = Om x_phys, Om = sqrt(theta/V), theta = .95, lam = 4/Om; physical moments: E S^2_phys = (V/theta) p2, '
                 'E S^4_phys = (V/theta)^2 E S^4; leak = a1 I2 sup_{z>=1} d(z)|M^(z + i lam/2)|^2 with d(z) = cos^2 sqrt(theta) - cos_+^2(sqrt(theta) z); '
                 'leak_sup is the sup WITHOUT the factor a1 I2; leak_over_V uses a1 I2 = .6303 * .8833. Every number is a rigorous upper bound '
                 '(intervals [lo, up] where both are given) unless the key says otherwise. K >= 0 ((F1): asym-01 for the family, filtB-01 for the shapes) '
                 'is used for E|S|, E|S|^3 and the Markov tail.'),
    labels=dict(family='COMPUTER-CHECKED closed forms, monotone in c (asym-01 sections 5, 7)', shapes='COMPUTER-CHECKED (asym-01 section 7.2; independent of filtB except (F1))'),
    family=dict(definition='M1 = m(x) w(2x/c)/Z1, w(t) = (1-t^2)^3_+, M2 = Fej(x)(1-x^2/c^2)^2_+/Z2, K = (1-eta) M1*M1 + eta M2*M2, eta = 5 c^-1.5, c = .055 Om, lam = .22/c',
                valid_for='every real c >= 20000, i.e. every V <= theta (.055/20000)^2 = 7.184375e-12; needed for V in (0, 1.709e-12) (c > 41002)',
                formulas=F,
                values={k: {kk: fam[k][kk] for kk in keep if kk in fam[k]} for k in ('at_c0', 'at_41002', 'at_1e6', 'at_1e9')},
                values_note='at_c0 values hold for every c >= 20000 for the quantities stated as decreasing in the formulas; growing ones: use the formula',
                sharp_check=dict(at_c0=fam['sharp_at_c0'], at_41002=fam['sharp_at_41002'],
                                 note='acb.integral moments and closed-form leak majorant at that c only (COMPUTER-CHECKED at the single c)'),
                aux=dict(max_q=fam['LAM_maxq'], max_f=fam['FMAX'], int_f=fam['int_f'])),
    shapes=sh['shapes'])
json.dump(out, open('data/asym/interface.json', 'w'), indent=1)
print('wrote data/asym/interface.json: family + %d shapes' % len(out['shapes']))
