# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/negcontrol.py -- negative control for the enclosure of Y (cert:auxiliary-Y): one Chebyshev coefficient of the approximant is changed by 1e-6;
the certified residual of the integral equation must rise from about 1e-30 to the size of the change.  Output: data/ref2/negcontrol.json."""
import sys; sys.path.insert(0, 'code/ref2')
import ycert as Y
from ysolve import *
r = Ref(verbose=False); RHS, _, _ = rhs_pw(r); J = json.load(open(Y.OUT + 'Ytilde.json'))
P = [fmpq(*map(int, q.split('/'))) for q in J['P']]; co = [[fmpq(*map(int, c.split('/'))) for c in cc] for cc in J['coef']]
def res(c): return arb(supnorm(residual_pw(r, cheb_to_pw(P, c), RHS)))
clean = res(co); out = dict(unchanged=float(clean), changed=[]); print('pieces %d, residual of the approximant %s' % (len(co), clean.str(6)))
for i, k in ((0, 0), (0, 1), (len(co) // 2, 0), (len(co) // 2, 3), (len(co) - 1, 0), (len(co) - 1, 2)):
    c = [list(q) for q in co]; c[i][k] += fmpq(1, 10 ** 6); v = res(c); print('piece %d, coefficient %d changed by 1e-6: residual bound %s' % (i, k, v.str(6))); out['changed'].append([i, k, float(v)])
assert out['unchanged'] < 1e-29 and all(v[2] > 1e-7 for v in out['changed']); print('negative control OK'); json.dump(out, open(Y.OUT + 'negcontrol.json', 'w'), indent=1)
