# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: high precision approximants (a~,b~,h~,w~,p~) by Newton with a double precision inverse Jacobian and an exact arb residual.
Output data/refaudit/approx.json (decimal strings).  This step is NOT a proof: the proof is certify.py."""
import sys,time; sys.path.insert(0,'code/refaudit')
import numpy as np
from core import *
import dbl
from numpy.polynomial import legendre as L
OUT='data/refaudit/'
def partition(b,extra=()):
    """exact partition of [b,1]: kb, 1-kb and optional extra points (m,k) -> m+kb"""
    P={fmpq(1)}; k=1
    while k*b<1: P.update(q for q in (k*b,1-k*b) if q>=b); k+=1
    P.update(m+k*b for m,k in extra if b<m+k*b<1); return sorted(P)
class HP:
    def __init__(s,b,n,extra=()):
        s.b=b; s.n=n; s.P=partition(b,extra); s.K=len(s.P)-1; s.top=s.P.index(1-b); s.N=s.K*n
        s.z=[arb.legendre_p_root(n,k).mid() for k in range(n)]; s.z.sort(key=float)
        V=arb_mat(n,n,[x**j for x in s.z for j in range(n)]); s.Vi=V.inv()
        s.c=[(u+v)/2 for u,v in zip(s.P[:-1],s.P[1:])]; s.r=[(v-u)/2 for u,v in zip(s.P[:-1],s.P[1:])]
        s.Pf=np.array([fl(arb(q)) for q in s.P]); s.cf=(s.Pf[1:]+s.Pf[:-1])/2; s.rf=(s.Pf[1:]-s.Pf[:-1])/2; s.zf=np.array([float(x) for x in s.z])
        s.T=(s.cf[:,None]+s.rf[:,None]*s.zf).ravel(); Vf=L.legvander(s.zf,n-1); s.Vfi=np.linalg.inv(Vf)
    def poly(s,vals): c=s.Vi*arb_mat(s.n,1,vals); return arb_poly([c[i,0].mid() for i in range(s.n)])
    def pw(s,U): return PW(s.P,[s.poly(U[i*s.n:(i+1)*s.n]) for i in range(s.K)])
    def nodal(s,F):                                     # values of a PW (whose partition refines or not s.P) at the nodes
        out=[]
        for i in range(s.K):
            for z in s.z:
                # node x=c_i+r_i z : locate the piece of F with the float, evaluate with balls
                xf=s.cf[i]+s.rf[i]*float(z); k=min(max(bisect.bisect_right(F.F,xf)-1,0),len(F.f)-1)
                out.append(F.f[k]((arb(s.c[i]-F.c[k])+arb(s.r[i])*z)/arb(F.r[k])))
        return out
    def rows(s,x):
        i=min(max(int(np.searchsorted(s.Pf,x.mean()))-1,0),s.K-1); return i,L.legvander((x-s.cf[i])/s.rf[i],s.n-1)@s.Vfi
    def matrices(s,hf):
        """double matrices of S_h and S_h^T on nodal values, hf = nodal values of h (double)"""
        n,N=s.n,s.N; S=np.zeros((N,N)); St=np.zeros((N,N)); gz,gw=L.leggauss(n+1); P=s.Pf; b=P[0]
        def seg(lo,hi,mv):
            cuts=np.unique(np.concatenate([[lo,hi],P[(P>lo)&(P<hi)],mv[(mv>lo)&(mv<hi)]])); 
            return [((l+r)/2+(r-l)/2*gz,gw*(r-l)/2) for l,r in zip(cuts[:-1],cuts[1:]) if r-l>1e-14]
        for k,t in enumerate(s.T):
            if 1-t>b:
                for x,g in seg(b,1-t,P-t):
                    i,A=s.rows(x); j,B=s.rows(x+t); hi_=A@hf[i*n:(i+1)*n]; hj=B@hf[j*n:(j+1)*n]
                    S[k,j*n:(j+1)*n]+=(g*hi_)@B; S[k,i*n:(i+1)*n]+=(g*hj)@A; St[k,i*n:(i+1)*n]+=(g*hj)@A
            if t-b>b:
                for x,g in seg(b,t-b,t-P):
                    i,A=s.rows(x); j,B=s.rows(t-x); St[k,i*n:(i+1)*n]+=(g*(B@hf[j*n:(j+1)*n]))@A
        return S,St
def solve(b,n,extra=(),digits=45,start=None,verbose=True,want_p=True):
    s=HP(b,n,extra); N=s.N; d0=dbl.solve(fl(arb(b)),14); hf=dbl.ev(d0,d0.h,s.T); af=d0.a
    S,St=s.matrices(hf); J=np.zeros((N+1,N+1)); J[:N,:N]=af*np.eye(N)+S; J[:N,N]=hf; J[N,:s.n]=L.legvander(np.array([-1.0]),s.n-1)@s.Vfi; Ji=np.linalg.inv(J)
    A,H=(arb(float(af)),[arb(float(v)) for v in hf]) if start is None else start[:2]
    hist=[]
    for it in range(12):
        h=s.pw(H); ph=corr(h,h,b,fmpq(1)); v=s.nodal(ph); R=[(A*H[k]+v[k]-1).mid() for k in range(N)]+[h.f[0](arb(-1)).mid()]
        mx=max(abs(float(x)) for x in R); hist.append(mx)
        if verbose: print('   h it',it,'res %.1e'%mx,flush=True)
        if mx<10.**(-digits): break
        d=Ji@np.array([float(x/arb(mx)) for x in R]); H=[(H[k]-arb(float(d[k]))*arb(mx)).mid() for k in range(N)]; A=(A-arb(float(d[N]))*arb(mx)).mid()
    h=s.pw(H)
    # adjoint
    Ai=np.linalg.inv(af*np.eye(N)+St); W=[arb(float(v)) for v in dbl.ev(d0,d0.w,s.T)] if start is None else start[2]
    for it in range(12):
        w=s.pw(W); cv=corr(even(w),h,b,fmpq(1)); v=s.nodal(cv); R=[(A*W[k]+v[k]-1).mid() for k in range(N)]; mx=max(abs(float(x)) for x in R)
        if verbose: print('   w it',it,'res %.1e'%mx,flush=True)
        if mx<10.**(-digits): break
        d=Ai@np.array([float(x/arb(mx)) for x in R]); W=[(W[k]-arb(float(d[k]))*arb(mx)).mid() for k in range(N)]
    w=s.pw(W); G=(inner(w,h)-1).mid(); p=None; Pv=None
    if want_p:
        Bi=np.linalg.inv(af*np.eye(N)+S); Pv=[arb(float(v)) for v in dbl.ev(d0,d0.p,s.T)] if start is None or start[3] is None else start[3]
        for it in range(12):
            p=s.pw(Pv); v1=s.nodal(corr(h,p,b,fmpq(1))); v2=s.nodal(corr(p,h,b,fmpq(1))); R=[(A*Pv[k]+v1[k]+v2[k]+H[k]).mid() for k in range(N)]; mx=max(abs(float(x)) for x in R)
            if verbose: print('   p it',it,'res %.1e'%mx,flush=True)
            if mx<10.**(-digits): break
            d=Bi@np.array([float(x/arb(mx)) for x in R]); Pv=[(Pv[k]-arb(float(d[k]))*arb(mx)).mid() for k in range(N)]
        p=s.pw(Pv)
    return s,A,h,w,p,G,(A,H,W,Pv)
if __name__=='__main__':
    ctx.prec=int(sys.argv[3]) if len(sys.argv)>3 else 420; n=int(sys.argv[1]); digits=int(sys.argv[2]); extra=((-1,8),(2,-8)); t0=time.time()
    b0=frac('0.160197160517'); b1=frac('0.160197160518'); s,A,h,w,p,G0,st=solve(b0,n,extra,digits,verbose=False,want_p=False); G1=None
    for k in range(8):
        s,A,h,w,p,G1,st=solve(b1,n,extra,digits,verbose=False,want_p=False); print('b',dec(arb(b1),45),'a',A.str(40,radius=False),'G=F(0)-1',G1.str(5),'time %.0f'%(time.time()-t0),flush=True)
        if abs(float(G1))<10.**(-digits+4): break
        b2=arb(b1)-G1*(arb(b1)-arb(b0))/(G1-G0); b0,G0=b1,G1; b1=frac(dec(b2,45))
    s,A,h,w,p,G1,st=solve(b1,n,extra,digits,verbose=True,want_p=True)
    D=55; cf=lambda F:[[dec(c,D) for c in (q.coeffs()+[arb(0)]*n)[:n]] for q in F.f]
    json.dump(dict(b=dec(arb(b1),45),a=dec(A,D),n=n,extra=list(extra),breaks=[ [str(q.p),str(q.q)] for q in s.P],note='local variable z=(x-c)/r on [P_i,P_{i+1}], monomial coefficients; approximants, see certify.py',
        h=cf(h),w=cf(w),p=cf(p)),open(OUT+'approx.json','w'),indent=0)
    print('a~',A.str(45,radius=False)); print('b~',arb(b1).str(45,radius=False)); m=A+h.integral(); print('m~',m.str(45,radius=False)); print('time %.0f'%(time.time()-t0))
