# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: rigorous bounds of the L^infinity -> L^infinity norms of (a+S_h)^{-1} and (a+S_h^T)^{-1} on L^infinity(b,1), uniformly for
|b-b~|<=d0, |a-a~|<=rho, sup|h-h~|<=rho (h, h~ extended by 0 to the left of b, b~).
(S_h d)(t)=int_b^1 [h(y-t)1_{y-t>=b}+h(y+t)1_{y+t<=1}]d(y)dy ; (S_h^T w)(x)=int_b^1 [h(x-t)1_{x-t>=b}+h(x+t)1_{x+t<=1}]w(t)dt.
LEMMA (PROVED).  n equal cells I_i of [b,1], eta=(1-b)/n, centres t_i. s_ij = h~(+-(y_j-t_i))+h~(y_j+t_i) (h~=0 outside [b~,1]).  T_n = operator with kernel s_ij on I_i x I_j.
 For t in I_i :  int_b^1 |s(t,y)-s_ij|dy <= tau1 := (1-b)[ 2*(3/4)*Lip*eta + 2*rho + 2*Lip*dd + 2*jmp ] + (hmax+rho)(eta+dd)  with Lip = bound of |h~'| on the pieces, jmp = |h~(b~)| + sum of the jumps of h~ in (b~,1) (about 1e-43), hmax=sup h~,
 dd = 2 d0 = bound for the displacement of the argument y+-t when b moves by d0 (centres move by <= d0 each).
 [each argument y-t, y+t differs from the centre value by |y-y_j|+|t-t_i|, whose y-average is <= eta/4+eta/2; the jump of h at 1 only matters where the indicator 1_{y+t<=1}
  differs from its value at the centres, a set of y of measure <= eta (+dd).]
 a+T_n is invertible iff a+M is (M=eta(s_ij)), and |(a+T_n)^{-1}| <= (1+|M(a+M)^{-1}|)/a; finally |(a+T)^{-1}| <= k/(1-k(tau1+rho)).
Arithmetic: arb balls; the approximate inverse X comes from LAPACK (no trust needed), its defect is verified in arb."""
from data import *
import numpy as np, time
def maxrow(M,n):
    m=arb(0)
    for i in range(n):
        r=arb(0)
        for j in range(n): r+=up(M[i,j])
        m=m.max(hi(r))
    return hi(m)
def inv_norms(D,n=400,d0=1e-6,rho=1e-5,prec=96,Lip=None,verbose=False):
    old=ctx.prec; ctx.prec=prec; b=arb(D.b); a=arb(D.a); eta=(1-b)/n; d0=arb(d0); rho=arb(rho); Lip=arb(Lip); hmax=1/a; out=[]
    jmp=up(D.h.f[0](arb(-1)))
    for i in range(len(D.h.f)-1): jmp+=up(D.h.f[i+1](arb(-1))-D.h.f[i](arb(1)))
    def hv(q):                                          # h~ at the arb point q (0 outside)
        if bool(q<b) or bool(q>1): return arb(0)
        if not (bool(q>b) and bool(q<1)): raise ValueError('ambiguous')
        k=bisect.bisect_right(D.h.F,float(q))-1; k=min(max(k,0),len(D.h.f)-1); return D.h.f[k]((q-arb(D.h.c[k]))/arb(D.h.r[k]))
    dif=[hv(eta*k) if k else arb(0) for k in range(n)]; summ=[hv(2*b+eta*(k+1)) for k in range(2*n-1)]
    tau1=(1-b+d0)*(arb('1.5')*Lip*(eta+d0)+2*rho+4*Lip*d0+2*jmp)+(hmax+rho)*(eta+4*d0)+4*hmax*d0   # last term: M uses eta(b~) instead of eta(b)
    for tr in (0,1):
        S=[[ (dif[(i-j) if tr else (j-i)] if ((i-j) if tr else (j-i))>0 else arb(0))+summ[i+j] for j in range(n)] for i in range(n)]
        M=arb_mat(n,n,[ (eta*x).mid() for r in S for x in r])      # midpoints: change is < 1e-20, absorbed in the next line
        slack=arb(0)
        for r in S:
            for x in r: slack=slack.max((eta*x).rad())
        slack=slack*n
        aM=arb_mat(n,n,[(a.mid() if i==j else arb(0))+M[i,j] for i in range(n) for j in range(n)])
        X=np.linalg.inv(np.array([[float(aM[i,j]) for j in range(n)] for i in range(n)])); XM=arb_mat(n,n,[arb(float(v)) for v in X.ravel()])
        E=XM*aM; E=arb_mat(n,n,[(1 if i==j else 0)-E[i,j] for i in range(n) for j in range(n)]); e=maxrow(E,n); nX=maxrow(XM,n); assert bool(e<arb('0.01'))
        MX=M*XM; nMX=maxrow(MX,n); nM=maxrow(M,n); nMi=nMX+nM*nX*e/(1-e)       # |M (a+M)^{-1}|
        k=(1+nMi)/a; tot=tau1+rho+slack+a.rad(); assert bool(k*tot<1); K=hi(k/(1-k*tot)); out.append(K)
        if verbose: print('  %s n=%d  |M(a+M)^-1|<=%.5f  k_n=%.5f tau1=%.5f  defect %.1e  => K<=%.5f'%('A^-T' if tr else 'A^-1',n,float(nMi),float(k),float(tau1),float(e),float(K)),flush=True)
    ctx.prec=old; return out
if __name__=='__main__':
    ctx.prec=300; D=load(); t=time.time()
    r,G=rngPW(D.h.der()); print('h~ range on [b,1]:',G[0].str(12),G[1].str(12)); Lip=hi(G[1].max(-G[0]))
    for n in (200,400): inv_norms(D,n,Lip=Lip,verbose=True); print('time',round(time.time()-t,1))
