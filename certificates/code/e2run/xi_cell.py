# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""Ingredients of Lemma gap-Xi in the critical cell (kernel A, delta in [0.050278, 0.052791], alpha' <= 0.0062118), and rounding jumps.

Prints (nine digits of upper ends of balls; the final comparisons use the upper ends themselves)
 (1) the jumps of W, Y, h, p and of their first derivatives at b, 2b, 1-b, 1, and the sums of the rounding jumps at the other partition points;
 (2) Sigma_0, Sigma_1, A, B, V and ||Xi|| with the choices printed after Lemma gap-Xi: delta_j in the negative powers, delta_{j+1} elsewhere,
     weights maximised over the part of I_delta within distance delta + 1/20 of the jump, |alpha'| maximal on the rectangle;
 (3) the four terms whose sum bounds sqrt(Q_g), read from the stored assembly.
delta_bound (bounds.py) sums over ALL partition points, so the rounding jumps are contained in Sigma_0, Sigma_1; the same holds for D_2 (PhiData.window)."""
import sys, json
sys.path.insert(0, 'code/e2run/g')
from bounds import *
R = RefObjects(verbose=False); rb = RefBounds(R, verbose=False); b = R.b; c = CUT; TINYJ = 1e-15
for nm in ('We', 'Ye', 'h', 'p'):
    S = rb.pd[nm].sing
    print('%-2s true jumps (x, value, derivative): %s' % (nm, ' '.join('(%.4f: %.9g, %.9g)' % (float(x), fup(J), fup(k)) for x, J, k in S if fup(J) > TINYJ or fup(k) > TINYJ)))
    print('   sum of the rounding jumps: values %.3e, first derivatives %.3e' % (fup(sum((J for _, J, _ in S if fup(J) <= TINYJ), arb(0))), fup(sum((k for _, _, k in S if fup(k) <= TINYJ), arb(0)))))
d1, d2 = fmpq(50278, 10 ** 6), fmpq(52791, 10 ** 6); ap = fmpq(6283965, 10 ** 7) + fmpq(4416, 10 ** 6) - R.aq; apa = arb(ap)
lo, hi = b - 2 * d2 - c, 1 + 2 * d2 + c; S0 = S1 = T0 = T1 = arb(0)
for nm, outer, fac in (('We', 1, arb(1)), ('Ye', 1, apa), ('h', 0, arb(1)), ('p', 0, apa)):
    for x, J, k in rb.pd[nm].sing:
        if lo <= x <= hi:
            w = Em(R, max(x - d2 - c, b - d2)) if outer else Ep(R, min(x + d2 + c, 1 + d2))
            S0 += fac * J * w; S1 += fac * k * w
            if fup(J) <= TINYJ: T0 += fac * J * w
            if fup(k) <= TINYJ: T1 += fac * k * w
S = Shape('A', verbose=False); kc = KConsts(S); V2 = arb(S.V_of(d2)); D, AB = delta_bound(R, rb, kc, d1, d2, aup(V2 * SAFE12), ap)
print('critical cell: |alpha\'| <= %.9g, V <= %.9g, Sigma_0 <= %.9g, Sigma_1 <= %.9g (rounding part %.2e, %.2e), A <= %.9g, B <= %.9g, |Xi| <= %.9g'
      % (float(ap), fup(V2), fup(S0), fup(S1), fup(T0), fup(T1), AB['A'], AB['B'], fup(D)))
Lx, Ld = lip_gap(R, rb, kc, d1, d2, ap); t = [fup(5 * arb('0.001') * Lx), fup(5 * arb(d2 - d1) * Ld), fup(5 * D)]
Q = max(json.load(open('data/e2run/assembly_A.json'))['worst']['gap'], key=lambda r: r['ratio'])['Qup']
print('sqrt(Q_g) <= %.9g = %.9g + %.9g + %.9g + %.9g ; Q_g <= %.9g' % (fup(arb(Q).sqrt()), fup(arb(Q).sqrt()) - sum(t), t[0], t[1], t[2], Q))
ok = fup(D) <= 0.02687438 and fup(S0) <= 3.20342 and fup(S1) <= 11.4434 and AB['A'] <= 852.974 and AB['B'] <= 3.018141 and Q <= 0.1141223 and fup(Lx) <= 10.15094 and fup(Ld) <= 2.959744
print('printed bounds hold:', ok); sys.exit(0 if ok else 1)
