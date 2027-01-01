# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: double precision solver for the reference (b fixed -> a,h,w,p).  Written from scratch, imports nothing from other pieces.
Unknowns: values at Gauss-Legendre nodes on the pieces of a partition of [b,1].  All integrals are split at every break and done by
Gauss-Legendre (exact for the piecewise polynomial interpolants).   NUMERICAL (floating point) only."""
import numpy as np
from numpy.polynomial import legendre as L
def partition(b,extra=False):
    P={1.0}; k=1
    while k*b<1-1e-12:
        for q in (k*b,1-k*b):
            if q>=b-1e-14: P.add(q)
        k+=1
    if extra:
        for q in (8*b-1,2-8*b,9*b-1,2-9*b,7*b-1,2-7*b):
            if b<q<1: P.add(q)
    P=sorted(P); Q=[P[0]]
    for q in P[1:]:
        if q-Q[-1]>1e-9: Q.append(q)
    return np.array(Q)
class Sol: pass
def solve(b,n=16,extra=False,a0=.6266,tol=1e-14,Lam=None):
    """h on [b,1] with a h+h*h=1 and h(b)=0; a unknown"""
    P=partition(b,extra); K=len(P)-1; z,wz=L.leggauss(n); V=L.legvander(z,n-1); Vi=np.linalg.inv(V)
    c=(P[1:]+P[:-1])/2; r=(P[1:]-P[:-1])/2; T=(c[:,None]+r[:,None]*z).ravel(); N=K*n
    gz,gw=L.leggauss(n+1)
    def rows(x):                       # interpolation rows at points x (one piece): (piece index, matrix)
        i=np.clip(np.searchsorted(P,x.mean())-1,0,K-1); return i,L.legvander((x-c[i])/r[i],n-1)@Vi
    # kernel tensors:  corr[k]: phi(T_k)=u^T C_k v  for int u(x)v(x+t)dx ;  conv[k]: int u(y) v(x-y) dy
    C=np.zeros((N,N,N),dtype=float); D=np.zeros((N,N,N),dtype=float)
    for k,t in enumerate(T):
        lo,hi=b,1-t
        if hi>lo:
            cuts=np.unique(np.concatenate([[lo,hi],P[(P>lo)&(P<hi)],(P-t)[(P-t>lo)&(P-t<hi)]]))
            for l,rr in zip(cuts[:-1],cuts[1:]):
                if rr-l<1e-14: continue
                x=(l+rr)/2+(rr-l)/2*gz; i,A=rows(x); j,B=rows(x+t); C[k,i*n:(i+1)*n,j*n:(j+1)*n]+=(A*(gw*(rr-l)/2)[:,None]).T@B
        lo,hi=b,t-b
        if hi>lo:
            cuts=np.unique(np.concatenate([[lo,hi],P[(P>lo)&(P<hi)],(t-P)[(t-P>lo)&(t-P<hi)]]))
            for l,rr in zip(cuts[:-1],cuts[1:]):
                if rr-l<1e-14: continue
                x=(l+rr)/2+(rr-l)/2*gz; i,A=rows(x); j,B=rows(t-x); D[k,i*n:(i+1)*n,j*n:(j+1)*n]+=(A*(gw*(rr-l)/2)[:,None]).T@B
    eb=np.zeros(N); eb[:n]=L.legvander(np.array([-1.0]),n-1)@Vi
    a=a0; h=np.clip((T-b)*2.5,0,1/a)
    for it in range(60):
        S=np.einsum('kij,j->ki',C,h)+np.einsum('kij,i->kj',C,h); R=a*h+np.einsum('kij,i,j->k',C,h,h)-1
        J=np.zeros((N+1,N+1)); J[:N,:N]=a*np.eye(N)+S; J[:N,N]=h; J[N,:N]=eb
        d=np.linalg.solve(J,-np.append(R,eb@h)); h=h+d[:N]; a+=d[N]
        if abs(d).max()<tol: break
    s=Sol(); s.b,s.a,s.P,s.n,s.K,s.T,s.h=b,a,P,n,K,T,h; s.Vi=Vi; s.c,s.r=c,r; s.W1=(r[:,None]*wz).ravel()
    S=np.einsum('kij,j->ki',C,h)+np.einsum('kij,i->kj',C,h); s.A=a*np.eye(N)+S
    # adjoint: a w(x)+int w(t)h(x-t)dt+int w(t)h(x+t)dt=1
    ST=np.einsum('kij,j->ki',D,h)+np.einsum('kij,j->ki',C,h); s.At=a*np.eye(N)+ST
    s.w=np.linalg.solve(s.At,np.ones(N)); s.p=np.linalg.solve(s.A,-h); s.C,s.D=C,D
    s.m=a+s.W1@h; s.F0=s.W1@(s.w*h); s.res=abs(R).max(); return s
def coef(s,u): return u.reshape(s.K,s.n)@s.Vi.T            # Legendre coefficients per piece
def ev(s,u,x,der=0):
    C=coef(s,u); x=np.atleast_1d(np.asarray(x,float)); i=np.clip(np.searchsorted(s.P,x,side='right')-1,0,s.K-1); out=np.zeros(x.shape)
    for k in range(s.K):
        q=i==k
        if q.any():
            ck=C[k] if der==0 else L.legder(C[k],der)/s.r[k]**der; out[q]=L.legval((x[q]-s.c[k])/s.r[k],ck)
    return np.where((x<s.b)|(x>1),0.,out)
if __name__=='__main__':
    import time
    for n in (8,12,16):
        t=time.time(); lo,hi=.1601,.1603
        f=lambda b: solve(b,n).F0-1
        b0,b1=lo,hi; f0,f1=f(b0),f(b1)
        for _ in range(6):
            b2=b1-f1*(b1-b0)/(f1-f0); b0,f0=b1,f1; b1=b2; f1=f(b1)
            if abs(f1)<1e-14: break
        s=solve(b1,n); print(n,'b*',repr(b1),'a*',repr(s.a),'m*',repr(s.m),'F0-1',s.F0-1,'res',s.res,'time',round(time.time()-t,1))
        print('   w(b)',ev(s,s.w,[s.b+1e-15])[0],"h'(b+)",ev(s,s.h,[s.b+1e-15],1)[0],'int w',s.W1@s.w,'m/2',s.m/2,'p(b)',ev(s,s.p,[s.b+1e-15])[0])
