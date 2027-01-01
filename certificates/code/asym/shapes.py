# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""shapes.py -- interface constants of the filtB shapes with c >= 358 (26 shapes, c = 358 ... 34168; shape c_i is used for
V in [th(.055/c_{i+1})^2, th(.055/c_i)^2], lam = 4/Om in [.22/c_{i+1}, .22/c_i]; c_27 := 41002), unit coordinates.
Shape (filtB-01 section 3): K = (1-eta) M1*M1 + eta M2*M2, eta = 5 c^-1.5 (the float filtB uses),
   M1 = m(x) w(2x/c)/Z1, w(t) = (1-t^2)^3_+;  M2 = Fej(x) (1-x^2/c^2)^2_+ / Z2.
COMPUTER-CHECKED: signed moments and Z by acb.integral (sharp.py), leak majorant in closed form (sharp.py), absolute moments
from consts.json; everything else is a closed-form inequality of [asym-01] section 7 evaluated in arb.
(F1) (K >= 0) for these shapes is filtB's certificate (needed only for the moment inequalities E|S| <= sqrt(p2), Markov tails).
usage: shapes.py      writes data/asym/shapes.json"""
import sys, json, math, time
sys.path.insert(0, 'code/asym')
import core, sharp
from core import arb, acb, A_, PI, up, lo
C = json.load(open('data/asym/consts.json'))
EX = arb(C['E_X']); X = C['X']; EM = {int(k): arb(v) for k, v in C['E_more'].items()}
C0, C1, C2 = arb(C['C0']), arb(C['C1']), arb(C['C2']); M0 = arb(C['m0'])
TH = sharp.TH; ST = sharp.ST
A1, I2 = arb('0.6303'), arb('0.8833')            # a1 <= .6303 (box B of round2-spec), I2 <= .8833 (round2-spec 2)
WB, BETA = arb('0.16192849'), arb('1.91897059')   # w(b), beta (round2-spec), for the (F3) budget term
SHAPES = [358, 430, 516, 620, 744, 892, 1070, 1284, 1540, 1848, 2218, 2662, 3194, 3832, 4598, 5518, 6622, 7946, 9536, 11444,
          13732, 16478, 19774, 23728, 28474, 34168]
NEXT = SHAPES[1:] + [41002]

def trig_int(P, c):
    """int_{-1}^{1} P(t) cos(c t) dt for a polynomial P (Fractions), c >= 1, exact IBP in acb"""
    from fractions import Fraction as Fr
    cc = arb(c); ic = acb(0, 1) * cc; e1 = ic.exp(); e2 = (-ic).exp(); tot = acb(0); D = list(P); pw = 1 / ic; k = 0
    while any(v != 0 for v in D):
        p1 = sum(D); pm1 = sum(v * (-1)**i for i, v in enumerate(D))
        tot += (-1)**k * (A_(Fr(p1)) * e1 - A_(Fr(pm1)) * e2) * pw
        D = core.pder(D) if len(D) > 1 else [0]; pw = pw / ic; k += 1
    return tot.real

def one(c, cn, nz=1500):
    t0 = time.time()
    eta = arb(5 * float(c)**-1.5)
    Z1 = sharp.moment1(c, 0); s2_1 = sharp.moment1(c, 1); s4_1 = sharp.moment1(c, 2)
    Z2 = sharp.moment2(c, 0); s2_2 = sharp.moment2(c, 1); s4_2 = sharp.moment2(c, 2)
    # consistency with closed forms for M2 (both rigorous; must overlap)
    from fractions import Fraction as Fr
    W2 = [Fr(1), Fr(0), Fr(-2), Fr(0), Fr(1)]; W2t2 = [Fr(0), Fr(0), Fr(1), Fr(0), Fr(-2), Fr(0), Fr(1)]
    cl2 = arb(c) / PI * (arb(16) / 15 - trig_int(W2, c)); cl4 = arb(c)**3 / PI * (arb(16) / 105 - trig_int(W2t2, c))
    assert s2_2.overlaps(cl2) and s4_2.overlaps(cl4), (c, s2_2, cl2, s4_2, cl4)
    absx2 = 2 * acb.integral(lambda x, an: x * sharp.fej_acb(x) * (1 - (x / c)**2)**2, 0, arb(c), rel_tol=1e-25, abs_tol=1e-25).real
    mu2_1, mu4_1 = s2_1 / Z1, s4_1 / Z1; mu2_2, mu4_2 = s2_2 / Z2, s4_2 / Z2
    p21, p22 = 2 * mu2_1, 2 * mu2_2
    p2 = (1 - eta) * p21 + eta * p22
    E4_1 = 2 * mu4_1 + 6 * mu2_1**2; E4_2 = 2 * mu4_2 + 6 * mu2_2**2
    m4 = (1 - eta) * E4_1 + eta * E4_2
    Z1lo, Z2lo = lo(Z1), lo(Z2)
    Vhi = TH * (arb('0.055') / c)**2; Vlo = TH * (arb('0.055') / cn)**2
    lam_hi = 0.22 / c
    (L1, z1), (L2, z2) = sharp.leak_sups(float(c), math.nextafter(lam_hi, math.inf), Z1lo, Z2lo, nz=nz)
    Lsup = (1 - eta) * arb(L1) + eta * arb(L2)
    mc2 = abs(sharp.m_acb(acb(arb(c) / 2)).real); fejc = sharp.fej_acb(acb(c)).real
    a1 = C0 / Z1; ax1 = C1 / Z1; ax2_1 = C2 / Z1
    TM1A = {r0: 2 * EM[r0] / (3 * Z1) for r0 in (20, 50, 100)}
    out = dict(c=c, c_next=cn, V_range=[lo(Vlo), up(Vhi)], lam_range=[0.22 / cn, lam_hi], eta=float(eta.mid()),
               Z1=[lo(Z1), up(Z1)], Z2=[lo(Z2), up(Z2)],
               p21=up(p21), p22=up(p22), p2=up(p2),
               mu2_1=[lo(mu2_1), up(mu2_1)], mu4_1=[lo(mu4_1), up(mu4_1)], mu2_2=[lo(mu2_2), up(mu2_2)], mu4_2=[lo(mu4_2), up(mu4_2)],
               ES4_1=up(E4_1), ES4_2=up(E4_2), ES4=up(m4), ES2=up(p2), EabsS=up(p2.sqrt()), EabsS3=up((p2 * m4).sqrt()),
               C4_ES4_over_V2=up(m4 / TH**2),
               M1_abs1=up(a1), M2_abs1=1.0, M_abs1=up((1 - eta) * a1 + eta),
               M1_absx=up(ax1), M2_absx=up(absx2 / Z2), M_absx=up((1 - eta) * ax1 + eta * absx2 / Z2),
               M1_x2abs=up(ax2_1), M2_x2abs=up(mu2_2), M_x2abs=up((1 - eta) * ax2_1 + eta * mu2_2),
               sup_M1=up(M0 / Z1), sup_M2=up(1 / (2 * PI * Z2)),
               edge_M1=dict(support=float(c) / 2, C2_at_edge=True, jump_M1ppp=up(384 * mc2 / (arb(c)**3 * Z1))),
               edge_M2=dict(support=float(c), C1_at_edge=True, jump_M2pp=up(8 * fejc / (arb(c)**2 * Z2))),
               TM1_A3={str(r0): up(v) for r0, v in TM1A.items()}, TM2_A1=up(4 / (PI * Z2)),
               TK1_A3={str(r0): up(2 * a1 * 8 * v) for r0, v in TM1A.items()}, TK2_A1=up(16 / (PI * Z2)),
               L1=L1, L2=L2, z_argmax=[z1, z2], leak_sup=up(Lsup), leak_over_V=up(A1 * I2 * Lsup / Vlo),
               F3a_budget_term=up(arb('0.5') * WB * BETA * arb('2.7') * m4 * Vhi / TH**2),
               F3b_tail=up(eta * p22 * Vhi / (TH * arb('0.0602')**2)))
    # tail values at a few radii (unit coordinates), best of the forms of [asym-01] 7.4
    tk = {}
    for name, fr in (('c/4', 0.25), ('c/2', 0.5), ('0.7596c', 0.7596), ('0.9127c', 0.9127), ('c', 1.0)):
        r = arb(c) * arb(fr)
        markov = min(up(p2 / r**2), up(m4 / r**4))
        cands = [markov]
        if lo(r) >= 200: cands.append(up((1 - eta) * 2 * a1 * 8 * TM1A[100] / r**3 + eta * 16 / (PI * Z2 * r)))
        if fr >= 1.0: cands.append(up(eta * p22 / r**2))
        tk[name] = min(cands)
    out['TK_at'] = tk
    out['seconds'] = round(time.time() - t0, 2)
    return out

if __name__ == '__main__':
    res = []
    fb = {int(json.loads(l)['c']): json.loads(l) for l in open('data/filtB/cert_all.jsonl')}
    for c, cn in zip(SHAPES, NEXT):
        o = one(c, cn)
        f = fb[c]
        o['filtB'] = dict(p2_upper=f['p2_upper'], m4_upper=f['m4_upper'], Z1=f['Z1'], Z2=f['Z2'], eta=f['eta'])
        res.append(o)
        print('c %6d  p2 %.6f (filtB %.6f)  ES4 %.6g (filtB %.6g)  Z1 %.10f  Z2 %.8f  |M|1 %.6f  leak/V %.3e  F3a %.2e  F3b %.2e  [%.1fs]' % (
            c, o['p2'], f['p2_upper'], o['ES4'], f['m4_upper'], o['Z1'][0], o['Z2'][0], o['M_abs1'], o['leak_over_V'], o['F3a_budget_term'],
            o['F3b_tail'], o['seconds']), flush=True)
    json.dump(dict(note='[asym-01] section 7; unit coordinates; all values rigorous upper bounds unless given as [lo, up]',
                   a1I2=[0.6303, 0.8833], shapes=res), open('data/asym/shapes.json', 'w'), indent=1)
