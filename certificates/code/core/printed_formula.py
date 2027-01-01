# Erdos Problem 170, certificate package.  Piece core: Section 8 and Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""core/printed_formula.py -- the explicit lower bound beta_cl(V) of Section 8, evaluated with the rounded decimal coefficients exactly as printed (eqs. cluster-moments, cluster-r, cluster-n,
cluster-x, cluster-c, cluster-beta) on the 360 intervals of V of data/core/assembly.json and for the uniform family.  Ball arithmetic, 200 bits; decimals are exact rationals.
Independent control of assemble.py, which works with unrounded constants: the coefficients are rounded in the unfavourable direction, so the values are slightly smaller.
Usage: printed_formula.py [path/to/08-cluster.tex]      (with a file name: also checks that every coefficient occurs in the text)
Output: data/core/printed_formula.json"""
import sys, json
from fractions import Fraction
from flint import arb, fmpq, ctx
ctx.prec = 200
TEXT = '''0.0158 2.533769 13.629989 0.239747 125.303391 48.789102 22.746924 25.663279 2.283874 0.024668 2.337008 6.398829 2.342193 10.353323 0.741141 0.661556 3.681019 0.161071 0.441020 6.200548
12.750071 23.978665 12.853570 12.750070 15.573540 91.196635 29.017704 2.301765 0.824952 58.839909 1.646292 0.006212 0.004679 2.1528 22.6 0.155368001 2.7 0.035017 0.095877 0.112552 0.556406'''.split()
def rat(x): f = Fraction(x); return fmpq(f.numerator, f.denominator)
def d(s): assert s in TEXT, s; return arb(rat(s))
def A(s): return arb(rat(s))
UP = arb(1) + arb(10) ** -12                                              # decimals or doubles of the JSON files, rounded to nearest there
def lo(x): return x.lower()
def hi(x): return x.upper()
X0 = A('0.05')
def beta(vlo, vhi, s1, s2, s3, s4, tK, tE, M2, leak):
    """(lower bound of beta_cl, of c_2^+, of c_2^-) for all V in [vlo, vhi]; s2: two-sided enclosure (c_3^+ increases with s_2); s1, s3, s4, tK, tE, M2 = M_eff^2, leak = L/V: enclosures or upper bounds"""
    V = arb(vlo).union(arb(vhi)); r2 = V.sqrt() if vlo > 0 else arb(0).union(arb(vhi).sqrt()); r4 = arb(vlo).sqrt().sqrt().union(arb(vhi).sqrt().sqrt())
    t2 = s2 + 2; t3 = s3 + 6 * s1 + 2 * X0; t4 = s4 + 12 * s2 * V + 2 * X0 ** 2; r = d('0.0158') - d('2.533769') * V
    nl = d('13.629989') * r2 + d('0.239747') * r4; nA = d('125.303391') * r2 + d('48.789102') * r4; n2 = d('22.746924')
    x1 = M2 / (2 * r) * nl * nA; x2 = M2 / (4 * r) * (V * nA ** 2 + 2 * r2 * nl * n2); x3 = M2 / (2 * r) * r2 * nA * n2; x4 = M2 / (4 * r) * n2 ** 2; ap, am = d('0.006212'), d('0.004679')
    c1p = -d('25.663279') - d('2.283874') * t2 - d('0.024668') * t3 - d('2.337008') * s3 - d('6.398829') * s4 - d('2.342193') * tK - x1
    c1m = d('10.353323') + d('0.741141') * t2 - d('0.661556') * t3 - d('3.681019') * s2 - d('0.161071') * s3 - d('0.441020') * s4 - d('2.342193') * tK - d('6.200548') * tE - x1
    root = (t2 * V).sqrt() if vlo > 0 else arb(0).union((hi(t2) * arb(vhi)).sqrt())
    c3p = -d('12.750071') + d('23.978665') * t2 * V - d('12.853570') * s2 * V - x3; c3m = d('12.750070') - d('15.573540') * root - d('91.196635') * t2 * V - d('29.017704') * s2 * V - x3
    c2 = d('2.301765') + d('0.824952') * t2 * V - d('58.839909') * s2 * V - x2
    c2p = c2 - d('1.646292') * s3 * V + ap * arb.min(arb(0), lo(c3p)) - ap ** 2 * x4; c2m = c2 + am * arb.min(arb(0), lo(c3m)) - am ** 2 * x4; assert c2p > 0 and c2m > 0
    neg = lambda c: arb.max(-lo(c), arb(0)); price = arb.max(hi(neg(c1p) ** 2 / (4 * lo(c2p))), hi(neg(c1m) ** 2 / (4 * lo(c2m))))
    b = d('2.1528') - d('22.6') * (s2 * V + X0 ** 2 / 6) - d('0.155368001') * (s2 + d('2.7') * s4) - d('0.035017') * t3 - d('0.095877') * t4 - d('0.112552') * tK - d('0.556406') * leak - M2 * nl ** 2 / (4 * r) - V * price
    return lo(b), lo(c2p), lo(c2m)

# Table tab:cluster-legendre: c, p_2, C_4, int|M|, E|S| and E|S|^3 in units of delta
LEG = {'A': ('13.27', '10.09295', '405.68', '1.023148', '0.190528', '0.022919'), 'B': ('16', '10.30060', '542.39', '1.036957', '0.156849', '0.014707'), 'C': ('21', '10.40689', '716.06', '1.046140', '0.118994', '0.0071178'),
       'G43': ('43.5', '10.77108', '1712.87', '1.054426', '0.057398', '0.0010551'), 'G80c': ('80', '10.43687', '2174.50', '1.054301', '0.031205', '0.00016130')}
TH = A('0.95')
if __name__ == '__main__':
    if len(sys.argv) > 1:
        s = open(sys.argv[1], encoding='utf-8').read(); miss = [z for z in TEXT if z not in s]; print('coefficients found in the text: %d of %d' % (len(TEXT) - len(miss), len(TEXT)), miss); assert not miss
    D = json.load(open('data/core/assembly.json')); mix = {r['c']: r for r in json.load(open('data/core/filters.json'))['filtB']}; I2 = A('0.630288') * A('0.88277962583'); best = {}; cp = cm = arb(9)     # leakV of assembly.json contains a_1 I_2
    for r in D['pieces']:
        a, b = rat(r['vlo']), rat(r['vhi']); V = arb(a).union(arb(b)); s = r['shape']; tK, tE = arb(rat(r['tKK'])) * UP, arb(rat(r['e1V'])) * UP; leak = arb(rat(r['leakV'])) * UP / I2
        if s in LEG:
            c, p2, C4, M1, E1, E3 = map(A, LEG[s]); z = beta(a, b, c * (V / TH).sqrt() * E1, (p2 - A('0.00001')).union(p2) / TH, c ** 3 * E3 / (TH * TH.sqrt()) * V.sqrt(), C4 * V, tK, tE, M1 ** 2, leak)
        else:
            m = mix[r['c']]; s2 = arb(rat(m['p2_hi'])) * UP / TH; s4 = arb(rat(m['m4_upper'])) * UP / TH ** 2 * arb(b); z = beta(a, b, (s2 * arb(b)).sqrt(), (arb(rat(m['p2_lo'])) / UP / TH).union(s2), (s2 * s4).sqrt(), s4, tK, tE, arb(rat(m['M1eff2_upper'])) * UP, leak)
        k = 'large' if s in LEG else 'small'; cp, cm = arb.min(cp, z[1]), arb.min(cm, z[2]); assert z[0] <= arb(rat(r['beta_core'])) * UP, 'larger than the value with unrounded constants'
        if k not in best or z[0] < best[k][0]: best[k] = (z[0], r['vlo'], r['vhi'])
    v = rat('7.184375e-12'); s2 = A('11.544913') / TH; s4 = A('3.8e-5'); b0 = A('0.16019716')
    u = beta(fmpq(0), v, (s2 * arb(v)).sqrt(), arb(0).union(s2), (s2 * s4).sqrt(), s4, s4 * arb(v) / ((b0 - A('0.11')) ** 2 * (b0 - A('0.1')) ** 4), s4 * 27 / (512 * A('0.042642202') ** 3), A('1.1158'), A('7.46e-6') / d('0.556406'))
    out = dict(rows=len(D['pieces']), large=best['large'][0].str(12), small=best['small'][0].str(12), uniform=u[0].str(12), c2_plus=arb.min(cp, u[1]).str(12), c2_minus=arb.min(cm, u[2]).str(12))
    print('beta_cl with the printed coefficients:', out); json.dump(out, open('data/core/printed_formula.json', 'w'), indent=1)
