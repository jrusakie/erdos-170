# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/opnorm2.py -- independent re-implementation (own code, other n) of Lemma 1 of refaudit-01 for A^T = a + S_h^T on L^inf(b,1):
    |(a+T)^{-1}| <= k/(1-k(tau+|a*-a~|)),  k = (1+|M(a~+M)^{-1}|_inf)/a~,  M = eta*(h~(x_i-x_j)+h~(x_i+x_j)),
    tau >= sup_x int |s(x,t)-s_n(x,t)| dt  (s = h*(x-t)+h*(x+t), s_n the step kernel at the cell centres),
    tau = (1-b~)(1.5 L eta + 2 rho) + (height+rho) eta + 32 (1+L+height+rho) Eb ,  rho = Eh + 2(jh+eps2) (h~ is Lipschitz up to its tiny jumps).
The inverse X is computed on a dyadic grid (no trust needed); the defect |I-X(a~+M)| is bounded in arb.  This is a cross-check of
refaudit's K' (which is the constant used in ycert.py)."""
import sys, time
sys.path.insert(0, 'code/ref2')
from base import *
import hashlib, pathlib, json
def upper(x,digits):
    a,e=map(int,x.upper().man_exp())
    t=(a<<max(0,e))*10**digits; den=1<<max(0,-e)
    c=-((-t)//den)
    assert c>=0 and 0<=c*den-t<den
    return str(c//10**digits)+'.'+str(c%10**digits).zfill(digits)
def trial(B,n):
    # Separate implementation. Solve AX=I at 208 bits and verify the
    # resulting 84-bit grid witness using the full interval B below.
    before=ctx.prec
    try:
        ctx.prec=208
        I=arb_mat(n,n)
        for k in range(n): I[k,k]=1
        Y=B.mid().solve(I)
        vals=[]; acc=hashlib.sha256()
        for v in Y.entries():
            q=v*(1<<84)
            z=(q.mid()+arb(0.5)).floor().unique_fmpz()
            if z is None or not bool(q>z-arb(0.5)) or not bool(q<z+arb(0.5)):
                raise ArithmeticError('ambiguous inverse coefficient')
            acc.update(int(z).to_bytes(12,'big',signed=True))
            vals.append(arb(z)/(1<<84))
        return arb_mat(n,n,vals),acc.hexdigest()
    finally: ctx.prec=before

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
    XM,xsha=trial(aM,n)
    E = XM * aM; E = arb_mat(n, n, [(1 if i == j else 0) - E[i, j] for i in range(n) for j in range(n)]); e = maxrow(E, n); assert bool(e < arb('0.01'))
    nX = maxrow(XM, n); nM = maxrow(M, n); nMX = maxrow(M * XM, n); nMi = U(nMX + nM * nX * e / (1 - e)); k = U((1 + nMi) / a)
    _, limits = rngPW(h, tol=1e-15)
    height = U((1 / a).max(up(limits[0])).max(up(limits[1])))
    Lh = r.R['L']; rho = U(r.Eh + 2 * (r.R['jh'] + r.R['eps'][1])); tau = U((1 - arb(b)) * (arb('1.5') * Lh * ae + 2 * rho) + (height + rho) * ae + 32 * (1 + Lh + height + rho) * r.Eb)
    tot = U(tau + r.Ea); assert bool(k * tot < 1); K = U(k / (1 - k * tot))
    # Output the exact upper endpoint and a directed decimal, without binary64 conversion.
    mant, exp = map(int, K.upper().man_exp())
    assert mant > 0
    units = -((-mant * 10**18) // (1 << (-exp))) if exp < 0 else (mant << exp)*10**18
    displayed = f'{units // 10**18}.{units % 10**18:018d}'
    print('%s n=%d: |M(a+M)^-1| <= %s, k_n <= %s, tau <= %s, defect <= %s  =>  norm of the inverse <= %s   (refaudit: %s)  time %.1f' % (
        'A^-T' if transpose else 'A^-1', n, upper(nMi,15), upper(k,15), upper(tau,15), upper(e,32), displayed, (r.Kt if transpose else r.K).str(6), time.time() - t0), flush=True)
    print('K_upper_dyadic', mant, exp, flush=True)
    if pathlib.Path('cert_details').is_dir():
        def dy(x):return list(map(int,x.upper().man_exp()))
        rec=dict(kind="second",n=n,bits=84,witness=xsha,defect=dy(e),nMX=dy(nMX),nM=dy(nM),nX=dy(nX),nMi=dy(nMi),k=dy(k),tau=dy(tau),total=dy(tot),K=dy(K))
        pathlib.Path('cert_details/opnorm2.json').write_text(json.dumps(rec,sort_keys=True))
    return K

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    run(n, transpose=True)
