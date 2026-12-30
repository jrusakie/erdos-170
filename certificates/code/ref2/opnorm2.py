# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/opnorm2.py -- independent re-implementation (own code, other n) of Lemma 1 of refaudit-01 for A^T = a + S_h^T on L^inf(b,1):
    |(a+T)^{-1}| <= k/(1-k(tau+|a*-a~|)),  k = (1+|M(a~+M)^{-1}|_inf)/a~,  M = eta*(h~(x_i-x_j)+h~(x_i+x_j)),
    tau >= sup_x int |s(x,t)-s_n(x,t)| dt  (s = h*(x-t)+h*(x+t), s_n the step kernel at the cell centres),
    tau = (1-b~)(1.5 L eta + 2 rho) + (1/a~+rho) eta + 10 (L+1/a~) Eb ,  rho = Eh + 2(jh+eps2) (h~ is Lipschitz up to its tiny jumps).
The inverse X is computed in double precision (no trust needed); the defect |I-X(a~+M)| is bounded in arb.  This is a cross-check of
refaudit's K' (which is the constant used in ycert.py)."""
import sys, time
sys.path.insert(0, 'code/ref2')
from base import *
import numpy as np

def maxrow(M, n):
    m = arb(0)
    for i in range(n):
        rr = arb(0)
        for j in range(n): rr += up(M[i, j])
        m = m.max(rr.upper())
    return U(m)

def run(n=600, prec=96, transpose=True):
    t0 = time.time(); r = Ref(verbose=False); a, b, h = r.a, r.bq, r.h; eta = (1 - b) / n
    vals = {}
    def hv(q):
        if q in vals: return vals[q]
        v = h.at(q) if b <= q <= 1 else arb(0); vals[q] = v; return v
    xs = [b + (2 * i + 1) * eta / 2 for i in range(n)]
    S = [[(hv(xs[i] - xs[j]) if transpose else hv(xs[j] - xs[i])) + hv(xs[i] + xs[j]) for j in range(n)] for i in range(n)]
    ctx.prec = prec; ae = arb(eta)
    M = arb_mat(n, n, [ae * x for row in S for x in row]); aM = arb_mat(n, n, [(a if i == j else arb(0)) + M[i, j] for i in range(n) for j in range(n)])
    Xd = np.linalg.inv(np.array([[float(aM[i, j].mid()) for j in range(n)] for i in range(n)])); XM = arb_mat(n, n, [arb(float(v)) for v in Xd.ravel()])
    E = XM * aM; E = arb_mat(n, n, [(1 if i == j else 0) - E[i, j] for i in range(n) for j in range(n)]); e = maxrow(E, n); assert bool(e < arb('0.01'))
    nX = maxrow(XM, n); nM = maxrow(M, n); nMX = maxrow(M * XM, n); nMi = U(nMX + nM * nX * e / (1 - e)); k = U((1 + nMi) / a)
    Lh = r.R['L']; rho = U(r.Eh + 2 * (r.R['jh'] + r.R['eps'][1])); tau = U((1 - arb(b)) * (arb('1.5') * Lh * ae + 2 * rho) + (1 / a + rho) * ae + 10 * (Lh + 1 / a) * r.Eb)
    tot = U(tau + r.Ea); assert bool(k * tot < 1); K = U(k / (1 - k * tot))
    print('%s n=%d: |M(a+M)^-1| <= %.5f, k_n = %.5f, tau = %.5f, defect %.1e  =>  norm of the inverse <= %.5f   (refaudit: %s)  time %.1f' % (
        'A^-T' if transpose else 'A^-1', n, float(nMi), float(k), float(tau), float(e), float(K), (r.Kt if transpose else r.K).str(6), time.time() - t0), flush=True)
    return K

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    run(n, transpose=True)
