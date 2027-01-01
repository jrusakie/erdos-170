# Erdos Problem 170, certificate package.  Piece fix3s: Section 9 and Appendix H; verify.py group(s): gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""fix3s/filt.py -- the filter constants used by the small-V certificate, for the filtB shapes c >= 358 (filtB-01 section 3).
Note: [smallv-01], section 2 ("Needs from filters") and 3.7.  Output: data/fix3s/filt.json.

Hypotheses checked here (physical coordinates, each component M_i of the mixture K = sum eta_i M_i*M_i):
  (H1) |M_i|_1 <= 1.08,   (H2) int |M_i(y)| |y| dy <= 7.0e-4,   (H3) int |M_i(y)| y^2 dy <= 3.0e-6.
Inputs: filtB-01's certified 1-D moments of M1inf (code/filtB/moments_inf.py, COMPUTER-CHECKED there):
  int_{|x|<=100} |M1inf| <= 1.074,  int_{|x|<=100} x^2 |M1inf| <= 14.405,  sup_{|x|>=100} x^4 |M1inf| <= 100.61;  int M1inf = q(0) = 1.
Fejer kernel Fej = G_{1-s} = (1 - cos x)/(pi x^2) >= 0 (closed form; everything below for M2 is exact arb).
Physical moments: 1/Om = sqrt(V/theta) <= .055/c on the V-range of shape c (filtB-01: shape c_i on [theta(.055/c_{i+1})^2, theta(.055/c_i)^2])."""
import sys, json
from flint import arb, ctx
ctx.prec = 128
OUT = 'data/fix3s/'
SHAPES = [358, 430, 516, 620, 744, 892, 1070, 1284, 1540, 1848, 2218, 2662, 3194, 3832, 4598, 5518, 6622, 7946, 9536, 11444, 13732, 16478,
          19774, 23728, 28474, 34168]
H1, H2, H3 = arb('1.08'), arb('7.0e-4'), arb('3.0e-6')
I0, I2 = arb('1.074'), arb('14.405')
# own rigorous tail constant (replaces filtB's sampled E_inf): with f(s) = (1-s)^3 q(s), f(1)=f'(1)=f''(1)=0, f'(0)=0, four integrations by parts give
#   |M1inf(x)| = |(1/pi) int_0^1 f(s) cos(sx) ds| <= (|f'''(1)| + |f'''(0)| + int_0^1 |f''''|) / (pi x^4),  int_0^1|f''''| <= (int_0^1 f''''^2)^(1/2)
from flint import fmpq_poly, fmpq
_q = fmpq_poly([fmpq(1), fmpq(3), fmpq(312, 100), fmpq(244, 100), fmpq(16598, 1000), fmpq(-31837, 1000), fmpq(27276, 1000), fmpq(1953, 100)])
_f = fmpq_poly([1, -1]) ** 3 * _q
assert _f(1) == 0 and _f.derivative()(1) == 0 and _f.derivative().derivative()(1) == 0 and _f.derivative()(0) == 0 and _f(0) == 1
_f3 = _f.derivative().derivative().derivative(); _f4 = _f3.derivative(); _g = (_f4 * _f4).integral()
T4 = (abs(arb(_f3(1))) + abs(arb(_f3(0))) + arb(_g(1) - _g(0)).sqrt()) / arb.pi()
L1inf = I0 + 2 * T4 / (3 * arb(100) ** 3)          # int |M1inf| (tail: |M1inf| <= T4/x^4 for |x| >= 100)
L2inf = I2 + 2 * T4 / arb(100)                     # int x^2 |M1inf|
pi = arb.pi()

def comp(ci):
    c = arb(ci); c1 = c / 2; s = .055 / c if False else arb('0.055') / c
    # component 1: M1 = M1inf (1 - x^2/c1^2)^3_+ / Z1;  (1 - (1-u)^3) <= 3u on [0,1];  Z1 >= 1 - 3 L2inf/c1^2 - int_{|x|>c1}|M1inf|
    Z1 = 1 - 3 * L2inf / c1 ** 2 - 2 * T4 / (3 * c1 ** 3)
    A1_1 = L1inf / Z1; m2_1 = L2inf / Z1
    m1_1 = ((I0 * I2).sqrt() + T4 / arb(100) ** 2) / Z1                              # Cauchy-Schwarz on |x|<=100 + tail int_{|x|>100} |x| T4/x^4
    # component 2: M2 = Fej (1 - x^2/c^2)^2_+ / Z2 >= 0, |M2|_1 = 1
    #   Z2 >= 1 - (2/c^2) int_{|x|<=c} Fej x^2 - int_{|x|>c} Fej >= 1 - (4/(pi c^2))(c + 1) - (2/pi)(1/c + 1/c^2)
    Z2 = 1 - 4 * (c + 1) / (pi * c ** 2) - 2 / pi * (1 / c + 1 / c ** 2)
    Cin = arb.const_euler() + c.log() - c.ci()                                      # int_0^c (1 - cos x)/x dx
    m1_2 = 2 * Cin / (pi * Z2)                                                       # int M2 |x| <= (1/Z2) int_{|x|<=c} Fej |x|
    Ic = c.sin() - 2 / c ** 2 * (c ** 2 * c.sin() + 2 * c * c.cos() - 2 * c.sin()) \
         + (c ** 4 * c.sin() + 4 * c ** 3 * c.cos() - 12 * c ** 2 * c.sin() - 24 * c * c.cos() + 24 * c.sin()) / c ** 4   # int_0^c cos x (1-x^2/c^2)^2
    m2_2 = 2 / (pi * Z2) * (8 * c / 15 - Ic)                                         # int M2 x^2 (exact up to 1/Z2)
    r = dict(c=ci, Z1_lo=Z1.lower(), Z2_lo=Z2.lower(), A1=[A1_1, arb(1)], A2=[s * m1_1, s * m1_2], B3=[s * s * m2_1, s * s * m2_2],
             unit_m1=[m1_1, m1_2], unit_m2=[m2_1, m2_2])
    return r

if __name__ == '__main__':
    out = []; ok = True
    print('tail constant sup_{|x|>=100} x^4|M1inf| <= %s (own, IBP);  int|M1inf| <= %s, int x^2|M1inf| <= %s' % (T4.str(8), L1inf.str(8), L2inf.str(8)))
    for c in SHAPES:
        r = comp(c)
        A1m = max(r['A1'][0].upper(), r['A1'][1].upper()); A2m = max(x.upper() for x in r['A2']); B3m = max(x.upper() for x in r['B3'])
        good = bool(A1m <= H1) and bool(A2m <= H2) and bool(B3m <= H3); ok &= good
        out.append(dict(c=c, A1=A1m.str(10, radius=False), A2=A2m.str(10, radius=False), B3=B3m.str(10, radius=False), Z1_lo=r['Z1_lo'].str(10, radius=False),
                        Z2_lo=r['Z2_lo'].str(10, radius=False), unit_m1=[x.upper().str(10, radius=False) for x in r['unit_m1']],
                        unit_m2=[x.upper().str(10, radius=False) for x in r['unit_m2']], hypotheses_ok=good))
        print('c=%5d  A1<=%s  A2<=%s (comp1 %s, comp2 %s)  B3<=%s  Z1>=%s Z2>=%s  ok=%s' % (c, A1m.str(6, radius=False), A2m.str(6, radius=False),
              r['A2'][0].upper().str(4, radius=False), r['A2'][1].upper().str(4, radius=False), B3m.str(6, radius=False), r['Z1_lo'].str(6, radius=False), r['Z2_lo'].str(6, radius=False), good))
    json.dump(dict(T4=T4.str(12), L1inf=L1inf.str(12), L2inf=L2inf.str(12), H1=str(H1), H2=str(H2), H3=str(H3), all_ok=ok, shapes=out), open(OUT + 'filt.json', 'w'), indent=1)
    print('all shapes c >= 358 satisfy (H1)-(H3):', ok)
