# Erdos Problem 170, certificate package.  Piece fix3g: Section 9 and Appendix H; verify.py group(s): gap-excess-large.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""fix3g/jumps.py -- Value and derivative jumps of the reference PWs at their break points (true singularities vs. approximation seams).
The a-priori bounds (bounds.py) treat the seams of the approximants as regular points; this lists their sizes (they enter only through the global slack)."""
import sys
sys.path.insert(0, 'code/e2run/g')
from bounds import *
R = RefObjects(verbose=False); b = float(arb(R.b).mid())
true_pts = [b, 1 - b, 1, 1 + b, 2 * b, 0.0, -b, 1.2]
for nm, F in (('h', R.h), ('p', R.p), ('W', restrict_to(R.Wfull, R.b, fmpq(6, 5))), ('Y', R.Ye), ('F', R.F), ('Fh', R.Fh), ('zeta', R.zeta)):
    d1 = F.der(); seams = []; trues = []
    for i in range(1, len(F.P) - 1):
        vl = F.f[i - 1](arb(1)); vr = F.f[i](arb(-1)); dl_ = d1.f[i - 1](arb(1)); dr = d1.f[i](arb(-1)); x = float(arb(F.P[i]).mid())
        rec = (x, float(abs(vr - vl).upper()), float(abs(dr - dl_).upper()))
        (trues if any(abs(x - t) < 1e-9 for t in true_pts) else seams).append(rec)
    mj = max((r[1] for r in seams), default=0.); mk = max((r[2] for r in seams), default=0.)
    print('%-5s pieces %3d  seams %3d: max value jump %.1e, max derivative jump %.1e | true break points: %s' % (nm, len(F.f), len(seams), mj, mk,
          ' '.join('(%.4f: %.3g, %.3g)' % r for r in trues)), flush=True)
