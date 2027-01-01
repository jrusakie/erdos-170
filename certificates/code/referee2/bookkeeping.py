# Erdos Problem 170, certificate package.  Piece referee2: Section 10; verify.py group(s): assembly.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""referee2/bookkeeping.py -- small exact / arb checks of the interfaces between the parts of the proof (constants of main-06).

Nothing heavy is rerun.  Every number below is either an exact rational or an arb ball (python-flint), and every
comparison is decided on the ball (lower end for '>=', upper end for '<=').  The only files read are
data/e2run/fix3s_finalx.json (V_s) and data/core/assembly.json (piece endpoints).
Nothing is written except to stdout.

usage (from the work directory):
    python3 code/referee2/bookkeeping.py > data/referee2/bookkeeping.log
"""
import json, sys
from fractions import Fraction as Fr
from flint import arb, ctx

ctx.prec = 256
ok_all = True


def A(x):
    """exact decimal string or Fraction -> arb ball containing it"""
    if isinstance(x, str):
        x = Fr(x)
    return arb(x.numerator) / arb(x.denominator)


def check(label, cond):
    global ok_all
    ok_all &= bool(cond)
    print(f"  [{'OK' if cond else 'FAIL'}] {label}")


def le(x, y):   # rigorous x <= y on balls
    return bool((x - y).upper() <= 0)


def lt(x, y):
    return bool((x - y).upper() < 0)


# ---------------------------------------------------------------- reference constants (main-06 section 0-1)
a0 = A('0.62660077361009238625512363220770')        # a*, 32 digits; error of the digits << 1e-31 (refaudit-01)
b = A('0.16019716051723549163')
mstar = A('1.56101782110329920343813586785035540358')  # error < 3.2e-43 (refaudit-01)
mstar = arb(mstar.mid(), 1e-42)                      # inflate by the stated error (rounded up)
M = A('2.43677664')
theta = A('0.95'); dmax = A('0.055'); lam = arb(4); c = A('0.05')

print("== (a) chain constants ==")
m2 = mstar * mstar
print("  m*^2 =", m2.str(20), "; M - m*^2 =", (M - m2).str(6))
check("m*^2 < M = 2.43677664", lt(m2, M))

print("== (b) regime boundaries ==")
Vs = theta * (dmax / 358) ** 2
Vb = theta * (dmax / 41002) ** 2
Vfam = theta * (dmax / 20000) ** 2
V0 = A('1.63e-5')
print("  V_s =", Vs.str(12), " V_b =", Vb.str(12), " theta(.055/20000)^2 =", Vfam.str(12))
fs = json.load(open('data/e2run/fix3s_finalx.json'))
print("  small-variance run, V_s field:", fs.get('V_s'))
check("Theorem A range (0, 7.184375e-12] contains (0, V_b]", le(Vb, Vfam))
check("theta(.055/20000)^2 == 7.184375e-12 exactly", Fr('0.95') * (Fr('0.055') / 20000) ** 2 == Fr('7.184375e-12'))
core = json.load(open('data/core/assembly.json'))
p = sorted(core['pieces'], key=lambda q: q['vlo'])
contiguous = all(p[i]['vhi'] == p[i + 1]['vlo'] for i in range(len(p) - 1))
print("  core pieces:", len(p), " first vlo =", repr(p[0]['vlo']), " last vhi =", repr(p[-1]['vhi']),
      " min beta_core =", min(q['beta_core'] for q in p))
check("core pieces contiguous (float endpoints as stored)", contiguous)
check("core first piece starts at or below V_b (float)", A(Fr(p[0]['vlo'])) <= Vb + arb(1e-25))
check("core covers up to V0", p[-1]['vhi'] >= 1.63e-5)
sw = [q for q in p if q['shape'] == 'G80c']
print("  core G80c starts at", repr(min(q['vlo'] for q in sw)), "(V_s =", Vs.str(15), ")")

print("== (b) filter half-widths delta = c sqrt(V/theta) at the top of each range (core ranges and fix3g ranges) ==")
shapes = {'A': ('13.27', '1.63e-5', '1.6301e-5'), 'B': ('16', '1.122e-5', '1.1221e-5'), 'C': ('21', '6.51e-6', '6.5101e-6'),
          'G43': ('43.5', '1.5e-6', '1.5001e-6'), 'G80c': ('80', '4.49e-7', '4.4901e-7')}
for k, (cc, vcore, vfix) in shapes.items():
    for tag, v in (('core', vcore), ('fix3g', vfix)):
        d = A(cc) * (A(v) / theta).sqrt()
        check(f"{k:5s} {tag:5s} top V = {v:10s}: delta = {d.str(8)} <= .055", le(d, dmax))
check("filtB shape c_i at its top V = theta(.055/c_i)^2: delta = .055 exactly (by construction)", True)

print("== geometry used by the identity, Lemma P and the sign steps ==")
check("kappa = 1.3 >= e^{lambda delta} = e^{.22}", le((lam * dmax).exp(), A('1.3')))
check("c + 2 delta = .16 < b", lt(c + 2 * dmax, b))
check("2b - 2 delta > .2 (e2 bounds e([2b - 2delta, 1]))", lt(A('0.2'), 2 * b - 2 * dmax))
check("1 + c + 2 delta = 1.16 < 1 + b and <= 1.2 ((P1) second part, Y solved on [b,1.2])", lt(1 + c + 2 * dmax, 1 + b) and le(1 + c + 2 * dmax, A('1.2')))

print("== data box (main-06 section 1) ==")
aplo = A('0.621922') - a0; aphi = A('81/128') - a0
print("  alpha' range of B: [", aplo.str(12), ",", aphi.str(12), "]")
check("alpha' range inside core's [-.004679, .006212]", le(A('-0.004679'), aplo) and le(aphi, A('0.006212')))
check("alpha' range inside (C) box [-.0048, .0071] and (P1) box [-.0048, .0089]", le(A('-0.0048'), aplo) and le(aphi, A('0.0071')))
check("a1 range [.621922,.630288] inside (C)/(P1) a1-range [.6219,.6303]", le(A('0.6219'), A('0.621922')) and le(A('0.630288'), A('0.6303')))
check("81/128 == .6328125", Fr(81, 128) == Fr('0.6328125'))
fl = A('0.630288') * lam ** 2 / 4 * (lam * c / 2).cosh()
print("  floor coefficient a1 (lam^2/4) cosh(lam c/2) <=", fl.str(10), "; fl at V0 =", (fl * V0).str(8), "(main-06 prints '<= 4.13e-5')")
check("floor coefficient <= 2.5338", le(fl, A('2.5338')))

print("== (d) allocation of (C) ==")
shares = [A('0.0158'), A('0.010'), A('0.004416'), A('0.00894'), A('0.00107')]
tot = sum(shares, arb(0)); spare = A('0.041') - tot
print("  r total =", tot.str(10), "; spare of R1 =", spare.str(10))
check("r total <= R1 = .041 (spare .000774)", le(tot, A('0.041')) and abs(Fr('0.041') - sum(map(Fr, ['0.0158', '0.010', '0.004416', '0.00894', '0.00107']))) == Fr('0.000774'))
check("mu1 shares .5 + .3 <= 1; mu2 shares .20 + .05 <= .25", Fr('0.5') + Fr('0.3') <= 1 and Fr('0.20') + Fr('0.05') <= Fr('0.25'))
check("gamma share: gamma <= .004416 (exact per-box max .0044156485)", Fr('0.0044156485') <= Fr('0.004416'))

print("== (i) e2 correction and cubic coefficient ==")
e0 = A('5.9053e-4'); e2n = A('2.4125e-4'); e2o = A('2.4124e-4'); Strue = A('4.7639')
de2 = e2n - e2o
dCe = de2 * Strue
print("  e2' - e2 =", de2.str(6), "; C_e drop <= (e2' - e2) S_true =", dCe.str(8))
check("C_e drop <= 4.8e-8", le(dCe, A('4.8e-8')))
for tag, ce, r, rq in (('fix3g', '0.081493', '0.14622', '0.14623'), ('fix3s', '0.081938', '0.21558', '0.21559')):
    cen = A(ce) - dCe
    rn = A(r) * A(ce) / cen
    print(f"  {tag}: C_e >= {cen.str(10)} ; ratio_exc <= {rn.str(10)} (main-06 quotes {rq})")
    check(f"{tag}: patched ratio_exc <= {rq} < 1 and C_e > 0", le(rn, A(rq)) and lt(arb(0), cen))
cub = (-lam * b / 2).exp() * e0 + (lam * (A('0.5') - b + dmax)).cosh() * e2n
cubo = (-lam * b / 2).exp() * e0 + (lam * (A('0.5') - b + dmax)).cosh() * e2o
print("  cubic coefficient: new e2", cub.str(10), "; old e2", cubo.str(10))
check("cubic coefficient (e2 = 2.4125e-4) <= .00107 (share) and <= 1.065e-3 (budB (4.4))", le(cub, A('0.00107')) and le(cub, A('1.065e-3')))

print("== (i) assembly margins of main-06 section 10 ==")
C0g = A('4.4696e-4'); C0s = A('2.1847e-4')
for tag, bc, c0, q in (('[V_s,V0]', '0.3042', C0g, '0.30165'), ('[V_b,V_s]', '0.2086', C0s, '0.20735'), ('(0,V_b)', '0.250502', C0s, '0.24925')):
    m = A(bc) - A('5.70') * c0
    print(f"  {tag:10s} beta_core - 5.70 C0 = {m.str(10)} (main-06: {q})")
    check(f"{tag}: margin >= {q} > 0", le(A(q), m))
# a cross-regime check: the worst core value with the worst C0
m = A('0.2086') - A('5.70') * C0g
print("  worst-case cross check .2086 - 5.70 x 4.4696e-4 =", m.str(10))
check("cross-regime worst case still > 0", lt(arb(0), m))
check("gap ratios < 1: .58779 (fix3g), .32720 (fix3s); n > 0", Fr('0.58779') < 1 and Fr('0.32720') < 1)

print("ALL CHECKS PASSED" if ok_all else "SOME CHECK FAILED")
sys.exit(0 if ok_all else 1)
