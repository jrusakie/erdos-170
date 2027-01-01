# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: exact Laplace/Fourier transform of v=1-mW.
For x>0: (v*mu)(x) restricted to the history x-u>0 :  a v(x)+int_0^x h(u)v(x-u)du = n(x),  n=0 for x>=1,
   n=a on (0,b),   n(x)=m int_b^{1-x} w(t)h(x+t)dt - int_x^1 h  on (b,1).
Hence V(s):=int_0^inf v(x)e^{-sx}dx = N(s)/M(s),  N(s)=int_0^1 n e^{-sx}dx,  M(s)=a+int_b^1 h(u)e^{-su}du,   v^(xi)=2 Re V(i xi).
For a piecewise polynomial f:  int f e^{-sx}dx = sum_X e^{-sX} sum_k [f^(k)](X) s^{-k-1}  ([.]=jump at the break X), an exact finite identity."""
from data import *
from wext import nodes_
class JumpTransform:
    """transform of a PW function: list of (X, arb_poly in y=1/s with coefficient of y^{k+1} = jump of f^(k) at X)"""
    def __init__(s,f):
        D=[f]; n=max(q.degree() for q in f.f)
        for _ in range(n): D.append(D[-1].der())
        s.X=[]; s.J=[]
        for j,X in enumerate(f.P):
            c=[arb(0)]
            for g in D: c.append((g.f[j](arb(-1)) if j<len(f.f) else 0)-(g.f[j-1](arb(1)) if j>0 else arb(0)))
            s.X.append(arb(X)); s.J.append(arb_poly(c))
        s.dJ=[q.derivative() for q in s.J]; s.ddJ=[q.derivative() for q in s.dJ]
    def __call__(s,z,der=0):
        """[T(z), T'(z), T''(z)] at acb z (nonzero)"""
        y=1/z; y2=y*y; T0=acb(0); T1=acb(0); T2=acb(0)
        for X,J,dJ,ddJ in zip(s.X,s.J,s.dJ,s.ddJ):
            e=(-z*X).exp(); j=J(y); T0+=e*j
            if der>=1:
                j1=-y2*dJ(y); T1+=e*(j1-X*j)            # d/dz J(1/z) = -y^2 J'(y)
                if der>=2: j2=y2*y2*ddJ(y)+2*y2*y*dJ(y); T2+=e*(j2-2*X*j1+X*X*j)
        return (T0,T1,T2)[:der+1]
def reduce_(F,P,n):
    """approximation of the PW function F (cells refining P) by polynomials of degree n-1 on the partition P; returns (G, rigorous sup error)"""
    z,Vi=nodes_(n); out=[]
    for u,v in zip(P[:-1],P[1:]):
        c,r=arb((u+v)/2),arb((v-u)/2); vals=[]
        for x in z:
            t=c+r*x; i=min(max(bisect.bisect_right(F.F,float(t))-1,0),len(F.f)-1); vals.append(F.f[i]((t-arb(F.c[i]))/arb(F.r[i])).mid())
        co=Vi*arb_mat(n,1,vals); out.append(arb_poly([co[i,0].mid() for i in range(n)]))
    G=PW(P,out); return G,supnorm(add(F,G,-1,merge(F.P,P)))
def setup(D,n=24,verbose=True):
    a,b,h,w,one=D.a,D.b,D.h,D.w,D.one; m=a+h.integral(); S=corr(w,h,b,one)                      # (w*h)(x)=int w(t)h(x+t)dt on [b,1]
    # H1(x)=int_x^1 h
    pol=[]; acc=arb(0); pr=[]
    for q,r in list(zip(h.f,h.r))[::-1]:
        I=q.integral()*arb(r); pol.append(arb_poly([acc+I(arb(1))])-I); acc=acc+I(arb(1))-I(arb(-1))
    H1=PW(h.P,pol[::-1]); nn=add(S.scale(m),H1,-1); P=[q for q in h.P]
    G,e=reduce_(nn,P,n); N=PW([fmpq(0)]+G.P,[arb_poly([a])]+G.f); hl=PW(h.P[:D.top+1],h.f[:D.top]); hh,eh=reduce_(hl,hl.P,n) if n<D.n else (hl,arb(0)); hh=PW(hh.P+[one],hh.f+[arb_poly([1/a])])   # eh = sup error on [b,1-b]; on [1-b,1] h~=1/a~ exactly
    if verbose: print('  sup error of n~: %.2e, of h~ reduced: %.2e'%(float(e),float(eh)))
    return m,N,hh,JumpTransform(N),JumpTransform(hh),e,eh
if __name__=='__main__':
    import numpy as np
    ctx.prec=600; D=load(); m,N,hh,TN,TH,e,eh=setup(D); a=D.a; ab=arb(D.b); wb=D.w.at(D.b)
    print('n(b+)=',N.at(D.b).str(12),'a-a m w(b)=',(a-a*m*wb).str(12),' n(1-)=',N.at(D.one,-1).str(5)," n'(1-)=",N.der().at(D.one,-1).str(12))
    for xi in ('0.001','1','4.4953','13','23.58','67.39','100','1000'):
        z=acb(0,arb(xi)); V=TN(z)[0]/(a+TH(z)[0]); print(xi,(2*V.real).str(15),' lead',(2*m*wb*(ab*arb(xi)).sin()/arb(xi)).str(10))
