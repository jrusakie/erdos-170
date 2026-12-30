# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/checks.py -- side conditions of the gap and excess budgets for large variance:
 (1) W' >= 0 on [b, b + .11] (budB's (G6), KW nondecreasing on [0,b): KW' = K*W' with K >= 0, the jump +w(b) at b, and -b out of reach);
 (2) TV(K_x') = |K_x''|_1 + 4 M(1)^2 for each shape (jumps of K_x': -2M(1)^2 at 0, +M(1)^2 at +-2), in arb,
     and TV(K') = TV(K_x')/delta^2 at the smallest delta of the shape's chain range (size of the second-derivative kernels in the slack lemma);
 (3) the 20 rectangles of perdelta.rectangles() cover the budget box B = {a1 in [A1LO, A1HI], 0 <= g <= GMAX, a1 + g <= 81/128} (exact
     rational check);
 (3b) the 8 alpha'-intervals of perdelta.apints() tile [A1LO - a0, SUMMAX - a0] exactly; ranges of alpha' over the rectangles;
 (4) the cubic coefficient of budB (4.4) with e0 = 5.9053e-4, e2 = 2.4125e-4;
 (5) a0 W + corr(W, h) - 1 = 0 on [b, 1.15] for the approximants (1 - F = 0 there, as used in Tg)."""
import sys
sys.path.insert(0, 'code/e2run/g')
from bounds import *
import perdelta as PD
from perdelta import rectangles, apints, A1LO, A1HI, GMAX, SUMMAX
R = RefObjects(verbose=False); b = R.b
Wd = restrict_to(R.Wfull, b, b + fmpq(11, 100)).der(); lo_, hi_ = rng_on(Wd, b, b + fmpq(11, 100))
print("(1) W' on [b, b+.11]: min %s  (>= 0: %s)" % (lo_.str(8), bool(lo_ > 0)))
BMAX = arb(fmpq(23, 100))                                                          # beta = lambda delta <= .22 < .23 on every chain range
for nm in SHAPES:
    S = Shape(nm, verbose=False); K2 = S.K.derivative().derivative()
    l1 = 2 * arb(pl1(K2, fmpq(0), fmpq(2), 2000)); m1sq = abs(arb(S.M(1))) ** 2
    tv = aup(l1 + 4 * m1sq)
    dmin = alo(arb(S.c) * (arb(S.Vlo) / arb(THETA)).sqrt())                       # smallest delta of the chain range (lower bound)
    print('(2) %-5s |K_x\'\'|_1 <= %.6g, M(1)^2 = %.4g: TV(K_x\') = |K_x\'\'|_1 + 4 M(1)^2 <= %.6g;  delta_min >= %.6f, TV/delta_min^2 <= %.4g'
          % (nm, fup(l1), fup(m1sq), fup(tv), fdn(dmin), fup(tv / dmin ** 2)))
    # Kt family: Kt_x(u) = e^{-beta u/2} K_beta(u) = (M_beta * M)(u) with M_beta(y) = e^{-beta y} M(y)  (K_beta(u) = int cosh(beta s) M(u/2-s) M(u/2+s) ds),
    # so D^2 Kt_x = DM * DM_beta (measures) and TV(Kt_x') <= TV(M) TV(M_beta) <= TV(M) e^beta (TV(M) + beta |M|_1); beta = 0 gives TV(K_x') <= TV(M)^2.
    tvM = arb(pl1(S.M.derivative(), -fmpq(1), fmpq(1), 4000)) + 2 * abs(arb(S.M(1))); M1 = arb(pl1(S.M, -fmpq(1), fmpq(1), 4000))
    tvKt = aup(tvM * BMAX.exp() * (tvM + BMAX * M1))
    print('(2) %-5s TV(M_x) <= %.6g: TV(K_x\') <= TV(M)^2 = %.6g (consistent: %s);  Kt family, beta <= .23: TV(Kt_x\') <= %.6g, / delta_min^2 <= %.4g'
          % (nm, fup(tvM), fup(tvM ** 2), bool(arb(tv) <= aup(tvM ** 2)), fup(tvKt), fup(tvKt / dmin ** 2)))
# (3) cover: B = {a1 in [A1LO, A1HI], 0 <= g <= GMAX, a1 + g <= SUMMAX}. Each rectangle [u,v]x[gl,gh]; check: the a1-bands tile [A1LO, A1HI],
# and on each band the gamma intervals tile [0, top] with top >= max over the band of min(GMAX, SUMMAX - a1) = min(GMAX, SUMMAX - u).
def covers(Rs, summax):
    bands = sorted(set((u, v) for (u, v, gl, gh) in Rs))
    ok = bands[0][0] == A1LO and bands[-1][1] == A1HI and all(bands[i][1] == bands[i + 1][0] for i in range(len(bands) - 1))
    for (u, v) in bands:
        gs = sorted((gl, gh) for (uu, vv, gl, gh) in Rs if (uu, vv) == (u, v))
        ok = ok and gs[0][0] == 0 and all(gs[i][1] == gs[i + 1][0] for i in range(len(gs) - 1)) and gs[-1][1] >= min(GMAX, summax - u)
    return ok, len(Rs), len(bands)
def in_cover(Rs, a1, g): return any(u <= a1 <= v and gl <= g <= gh for (u, v, gl, gh) in Rs)
print('(3) SUMMAX = %s = %s (exact); corners of B: (%s, 0), (%s, 0), (%s, %s), (%s, %s), (%s, %s)' % (SUMMAX, float(SUMMAX), A1LO, A1HI, A1HI, SUMMAX - A1HI,
      SUMMAX - GMAX, GMAX, A1LO, GMAX))
Rs = rectangles(); ok, nr, nb = covers(Rs, SUMMAX)
print('(3) rectangles cover the budget box B: %s (%d rectangles, %d a1-bands)' % (ok, nr, nb))
# (3b) alpha'-intervals: exact tiling of [A1LO - aq, SUMMAX - aq] (aq = refaudit's rational a0); alpha' over the rectangles
AI = apints(R.aq); okA = AI[0][0] == A1LO - R.aq and AI[-1][1] == SUMMAX - R.aq and all(AI[i][1] == AI[i + 1][0] for i in range(len(AI) - 1))
print("(3b) alpha'-intervals tile [a1min - a0, 81/128 - a0] = [%.10f, %.10f] exactly: %s" % (float(AI[0][0]), float(AI[-1][1]), okA))
aps = [(u + gl - R.aq, v + gh - R.aq) for (u, v, gl, gh) in Rs]
print("(3b) alpha' over the rectangles: min %.10f, max %.10f (inside (C)'s box [-.0048, .0071] and (P1)'s box [-.0048, .0089]: %s)" % (
      float(min(p for p, q in aps)), float(max(q for p, q in aps)), min(p for p, q in aps) >= fmpq(-48, 10 ** 4) and max(q for p, q in aps) <= fmpq(71, 10 ** 4)))
e0, e2 = arb(fmpq(59053, 10 ** 8)), arb(fmpq(24125, 10 ** 8)); dl = arb(fmpq(55, 1000))
c1 = (-2 * arb(b)).exp(); c2 = (arb(LAM) * (arb(fmpq(1, 2)) - arb(b) + dl)).cosh()
print('(4) cubic: e^{-2b} = %s, cosh(lambda(1/2 - b + .055)) = %s, e^{-2b} e0 + cosh(.) e2 = %s <= .00107' % (c1.str(6), c2.str(6), (c1 * e0 + c2 * e2).str(6)))
cub = c1 * e0 + c2 * e2
print('(4) e2 = 24125/10^8: cubic in %s, upper end %.10e, <= .00107: %s (margin .00107 - upper >= %.6e)'
      % (cub.str(12, radius=True), fup(cub), bool(cub < arb(fmpq(107, 10 ** 5))), fdn(arb(fmpq(107, 10 ** 5)) - aup(cub))))
# (5) F := a0 W + corr(W, h) = 1 on [b, 1.15] (defining equation of w on [b,1] and of W~ beyond 1): so 1 - F = 0 there, as used in Tg (omF = 0 on [b, inf))
Fr = corr(R.We, R.h, b, fmpq(23, 20)); Wr = restrict_to(R.Wfull, b, fmpq(23, 20))
D = add(Fr, Wr, R.a0, clip(merge(Fr.P, Wr.P), b, fmpq(23, 20))); lo5, hi5 = rng_on(PW(D.P, [q - 1 for q in D.f]), b, fmpq(23, 20))
print('(5) a0 W + corr(W,h) - 1 on [b, 1.15]: in [%s, %s]' % (lo5.str(3), hi5.str(3)))
