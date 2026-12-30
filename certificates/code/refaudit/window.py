# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit/window.py -- the comparison function f^0 of the explicit window in Theorem thm:reference: sup over [0, 1] of |f^0 - h~|.
f^0 = 0 on [0, 0.1602), = 1.11 + 0.928 u - 0.352 u^2 - 0.149 u^3 + 0.05 u^4 + 0.009 u^5 with u = 3 t - 3/2 on [0.1602, 0.8398], = 1.5959 on (0.8398, 1]; h~ = 0 on [0, b~).
Every interval of the common refinement of the two partitions is divided into 64 parts; on each part |f^0 - h~| <= value at the centre + half-width * bound of the derivative.
The jumps of f^0 are covered: each interval is closed and uses the formula valid inside it.  Ball arithmetic, 500 bits.  Output: data/refaudit/window.json."""
from data import *
ctx.prec = 500; D = load(); h = D.h; A, B = fmpq(1602, 10000), fmpq(8398, 10000)
f0 = arb_poly([arb(fmpq(z, 1000)) for z in (1110, 928, -352, -149, 50, 9)]); cells = 0; worst = arb(0)
assert D.b < A and D.P[0] == D.b and D.P[-1] == 1                       # on [0, b~) both functions vanish
for i, q in enumerate(h.f):
    l, r = h.P[i], h.P[i + 1]; c, rad = (l + r) / 2, (r - l) / 2; dq = q.derivative()
    for kind, x, y in ((0, max(l, fmpq(0)), min(r, A)), (1, max(l, A), min(r, B)), (2, max(l, B), min(r, fmpq(1)))):
        if not x < y: continue
        for k in range(64):
            s, t = x + (y - x) * k / 64, x + (y - x) * (k + 1) / 64; m, hw = (s + t) / 2, (t - s) / 2; X = arb(m) + arb(0, 1) * arb(hw); um, uX = 3 * arb(m) - arb('1.5'), 3 * X - arb('1.5')
            v = q(arb((m - c) / rad)) - (f0(um) if kind == 1 else arb('1.5959') if kind == 2 else 0); dv = dq((X - arb(c)) / arb(rad)) / arb(rad) - (3 * f0.derivative()(uX) if kind == 1 else 0)
            worst = worst.max(hi(up(v) + up(dv) * arb(hw))); cells += 1
S = '4.4e-4'; ok = bool(worst <= arb(S)); print('sup |f^0 - h~| <= %s  (%d cells);  <= %s: %s' % (worst.str(10), cells, S, ok))
in_window = bool(up(D.a - arb('0.6266')) < arb('1e-6')) and fmpq(160103, 10 ** 6) < D.b < fmpq(160297, 10 ** 6); print('|a~ - 0.6266| < 1e-6 and 0.160103 < b~ < 0.160297:', in_window)
json.dump(dict(sup=hi(worst).str(20), cells=cells, ok=ok, approximation_in_window=in_window), open(OUT + 'window.json', 'w'), indent=1); assert ok and in_window
