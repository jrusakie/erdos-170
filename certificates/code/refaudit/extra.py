# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: second, independent representation of v^ and further rigorous facts.
(V)  v^(xi)=nu^(xi)/|mu^(xi)|^2,  nu:=v*mu*mu~ = a m (1-F(|x|)) on (-b,b), 0 elsewhere;  |mu^(xi)|^2=a^2+2 sin(xi)/xi+2 int_0^b sigma(t)cos(xi t)dt.
Proof: v*mu=m(1-F) vanishes on [b,inf); so v*mu*mu~ vanishes on [b,inf), it is even, hence supported in [-b,b]; for 0<=x<b the convolution with mu~ only sees x+u>=b except the atom."""
import sys,time; sys.path.insert(0,'code/refaudit')
from fourier import *
from wext import extend,residual
import numpy as np
if __name__=='__main__':
    ctx.prec=600; t0=time.time(); G=VT(); D=G.D; a,b,h,w,one=D.a,D.b,D.h,D.w,D.one; ab=arb(b); m=G.m; zero=arb(0)
    Sw=corr(w,h,fmpq(0),b); f=PW(Sw.P,[1-q for q in Sw.f]); phi=corr(h,h,fmpq(0),b); sg=PW(phi.P,[q-1 for q in phi.f]); Tf,Ts=JumpTransform(f),JumpTransform(sg)
    def vh2(xi):
        z=acb(0,arb(xi)); x=arb(xi); return 2*a*m*Tf(z)[0].real/(a*a+2*x.sin()/x+2*Ts(z)[0].real)
    mx=0
    for xi in list(np.random.default_rng(1).uniform(.5,300,300))+[4.4953]:
        d=abs(float(vh2(float(xi))-G.point(float(xi)))); mx=max(mx,d)
    print('max |v^(formula N/M)-v^(formula nu/|mu^|^2)| on 301 points in (0.5,300):',mx); If=f.integral(); print('v^(0)=(2a/m) int_0^b(1-F) =',(2*a*If/m).str(20),'  int_0^b (1-F) =',If.str(18))
    s0min=min((float(a*a+2*arb(x).sin()/arb(x)+2*Ts(acb(0,arb(x)))[0].real),x) for x in np.arange(4.3,4.7,.0005)); print('min |mu^(xi)|^2 near 4.5:',s0min)
    # ---- zeros of G(xi)=int_0^b (1-F)cos(xi x)dx for ALL xi>0:   xi G = A sin(b xi)+B cos(b xi)+R,  A=f(b)-f''(b)/xi^2, B=f'(b)/xi, R=(1/xi^2) int f''' sin
    f1,f2,f3=f.der(),f.der().der(),f.der().der().der(); fb,f1b,f2b=f.at(b,-1),f1.at(b,-1),f2.at(b,-1); _,g3=rngPW(f3,tol=1e-15); f4=f3.der(); _,g4=rngPW(f4,tol=1e-12); j3=sum((up(f3.f[i+1](arb(-1))-f3.f[i](arb(1))) for i in range(len(f3.f)-1)),zero)
    TV3=up(f3.at(fmpq(0)))+up(f3.at(b,-1))+j3+ab*hi(g4[1].max(-g4[0])); print("  f=1-F: f(b)=%s f'(b)=%s f''(b)=%s ; f''' in [%s,%s], TV(f''' 1_(0,b)) <= %s"%(fb.str(12),f1b.str(12),f2b.str(12),g3[0].str(8),g3[1].str(8),TV3.str(6)))
    # |R|<=TV3/xi^3 ; |R'| <= 2TV3/xi^4+ b TV3/xi^3+2 sup.. (integrate by parts, d/dxi of sin(xi x) gives x cos) : |R'|<=2TV3/xi^4+(TV(x f'''))/xi^3 <= 2TV3/xi^4+2 b TV3/xi^3
    X0=arb(30); rho=fb-f2b/X0**2; R_=TV3/X0**3; Rp=2*TV3/X0**4+2*ab*TV3/X0**3; thp=lambda x: (f1b/x**2*(fb+f2b/x**2))/(fb-f2b/x**2)**2      # |theta'|<= (|B'|A+|B||A'|)/(A^2) bound
    print('   xi>=30: amplitude >= %s, |R|<=%s, |theta\'|<=%s < b, |R\'|<=%s'%(rho.str(5),R_.str(3),(f1b/X0**2*(1/rho)+f1b/X0*2*f2b/X0**3/rho**2).str(4),Rp.str(3)))
    # ---- decay: sup_{x>=0}|v|e^{lam1 x}, integrals
    s1,Bx,c1,res=decay(G); lam=-Bx.real; X=6; W,Rw,SW=extend(D,X,16,24,verbose=False); rw,eW=residual(D,W,Rw,verbose=False); V=PW([fmpq(0),b]+Rw.P[1:],[arb_poly([1])]+[1-m*q for q in Rw.f]); best=arb(0)
    for q,c,r in zip(V.f,V.c,V.r):
        for i in range(64):
            A,Bb=arb(-1)+arb(i)/32,arb(-1)+arb(i+1)/32; best=best.max(up(enclose(q,A,Bb))*(lam*(arb(c)+arb(r)*Bb)).exp())
    C14=res[1.4]; tail=2*abs(c1)+C14*(-(arb('1.4')-lam)*X).exp(); print('sup_{[0,%d]}|v|e^{lam1 x} <= %s ; for x>=%d: |v|e^{lam1 x} <= %s   => |v(x)| <= %s e^{-lam1 x} for all x>=0'%(X,best.str(8),X,hi(tail).str(8),hi(best.max(hi(tail))).str(6)))
    iabs=arb(0); iv=V.integral(); i2=arb(0)
    for q,r in zip(V.f,V.r):
        I=(q*q).integral(); i2+=arb(r)*(I(arb(1))-I(arb(-1)))
        for i in range(256): A,Bb=arb(-1)+arb(i)/128,arb(-1)+arb(i+1)/128; iabs+=arb(r)/128*abs(enclose(q,A,Bb))
    c0_=2*abs(c1); print('int_0^%d v = %s ; int_0^%d |v| = %s ; int_0^%d v^2 = %s'%(X,iv.str(15),X,iabs.str(6),X,i2.str(12)))
    tl=c0_/lam*(-lam*X).exp()+C14/arb('1.4')*(-arb('1.4')*X).exp(); print('int_0^inf |v| <= %s'%hi(iabs+tl).str(6))
    # ---- F on the negative side: F(-y)=a W(y)+int h(u)W(y+u)du
    K=corr(h,Rw,fmpq(0),fmpq(4)); Wp=PW([fmpq(0),b]+Rw.P[1:],[arb_poly([0])]+Rw.f); Fn=add(Wp.scale(a),K,1,clip(merge(Wp.P,K.P),fmpq(0),fmpq(4))); r=[q for q in Fn.P]
    n1,n2=Fn.der(),Fn.der().der(); gneg=PW(clip(Fn.P,fmpq(0),b),Fn.restrict(clip(Fn.P,fmpq(0),b)).f); q1=PW(gneg.P,[1-q for q in gneg.f])
    print('F(-0)=',Fn.at(fmpq(0)).str(15),"F'(-y) at 0:",n1.at(fmpq(0)).str(5)," F''(0-)=",n2.at(fmpq(0)).str(15),' F(-b+)=',Fn.at(b,-1).str(15),' F(-b-)=',Fn.at(b).str(15),' jump a w(b)')
    _,g=rngPW(gneg.der().der(),tol=1e-15); print("  F'' on (-b,0): [%s,%s]"%(g[0].str(12),g[1].str(12))); _,g=rngPW(gneg.der(),tol=1e-15); print("  d/dy F(-y) on (0,b): [%s,%s]"%(g[0].str(12),g[1].str(12))); print('  (1-F(-y))/y^2: at 0: %s, at b: %s'%((-n2.at(fmpq(0))/2).str(12),((1-Fn.at(b,-1))/ab**2).str(12)))
    d3n=gneg.der().der().der(); _,g=rngPW(d3n,tol=1e-12); print("  d^3/dy^3 F(-y) on (0,b): [%s,%s]"%(g[0].str(8),g[1].str(8)))
    _,g=rngPW(Fn,b,fmpq(4),tol=1e-12); print('  F(-y) on [b,4]: [%s,%s]'%(g[0].str(12),g[1].str(12))); print('time %.1f'%(time.time()-t0))
