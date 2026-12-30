# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: rigorous certificate (arb ball arithmetic + the lemmas of [refaudit-01], section 2).
certify(D,d0): for the approximants D=(a~,b~,h~,w~,p~) and every b with |b-b~|<=d0 proves
  (A) there is a solution (a_b,h_b) of  a h+h*h=1 on [b,1], h(b)=0, in an explicit sup-norm ball around (a~,h~);  (B) bounds for w_b, F_b;
  (C) strong convexity: m(b2) >= m(b1)+(1-F_{b1}(0))(a2-a1)+c(a2-a1)^2 for all b1,b2 in the window;
  (D) [if D is at the stationary point] existence, uniqueness in the window and location of b* with F_{b*}(0)=1, errors of a~,b~,h~,w~,m~.
All sup norms are over (0,1), functions extended by 0 to the left of their b."""
import sys,time; sys.path.insert(0,'code/refaudit')
from data import *
from opnorm import inv_norms
def U(x): return hi(arb(x))
def certify(D,d0,n=400,rho=None,verbose=True,stationary=True,fine=True):
    R={}; pr=(lambda *x:print(*x,flush=True)) if verbose else (lambda *x:None); s=lambda x,k=6: arb(x).str(k,radius=False)
    a,b,h,w,p,one=D.a,D.b,D.h,D.w,D.p,D.one; ba=arb(b); d0q=fmpq(int(round(d0*10**12)),10**12); d0=arb(d0q); zero=arb(0)
    sub=lambda F,k:PW(F.P,[q-k for q in F.f])
    # ---- residuals
    phi=corr(h,h,b-4*d0q,one); r1=sub(add(h.scale(a),phi,1,clip(merge(h.P,phi.P),b,one)),1); eps1=supnorm(r1); eps1p=supnorm(r1.der()); eps2=up(h.f[0](arb(-1)))
    W=even(w); Sw=corr(W,h,b,one); r3=sub(add(w.scale(a),Sw,1),1); eps3=supnorm(r3); eps3p=supnorm(r3.der())
    r4=add(add(corr(h,p,b,one),corr(p,h,b,one),1),add(p.scale(a),h,1),1); eps4=supnorm(r4)
    jh=zero
    for i in range(len(h.f)-1): jh+=up(h.f[i+1](arb(-1))-h.f[i](arb(1)))
    # ---- norms of the approximants
    dh=h.der(); _,g=rngPW(h,tol=1e-15); Hm=U(g[1]); assert bool(g[0]>-arb(10)**-8); negh=U((-g[0]).max(zero)); _,g=rngPW(dh,tol=1e-12); L=U(g[1].max(-g[0])); neg=U((-g[0]).max(zero)); TVh=U(2*Hm+2*neg+2*jh+2*eps2+arb(10)**-30)
    _,g=rngPW(p,tol=1e-12); Pm=U(g[1].max(-g[0])); dp=p.der(); _,g=rngPW(dp,tol=1e-9); Lp=U(g[1].max(-g[0])); _,g=rngPW(w,tol=1e-12); Wm=U(g[1]); assert bool(g[0]>0); wmin=lo(g[0])
    ng=PW(p.P,p.f); P2=inner(p,p).sqrt(); P1=U(P2*(1-ba).sqrt()); H1=U(h.integral()+2*negh); W1=U(w.integral())
    ph1=phi.der(); _,g=rngPW(ph1,b-d0q,b+2*d0q,tol=1e-12); sl_lo,sl_hi=lo(-g[1]),U(-g[0])                                  # -phi~' near b~
    c1hi=U(rngPW(dh,b,b+d0q,tol=1e-12)[1][1])
    rho=arb(rho) if rho is not None else U(80*d0); K,Kt=inv_norms(D,n,d0=float(d0)*1.0000001,rho=rho,Lip=L)
    pr(' eps1..4',s(eps1,3),s(eps2,3),s(eps3,3),s(eps4,3),' K=|A^-1| <=',s(K,5),' K\'=|A^-T| <=',s(Kt,5),' Hm',s(Hm),'L',s(L),'TV(h)',s(TVh),'Pm',s(Pm),'P1',s(P1),'Wm',s(Wm),'W1',s(W1))
    pb=lo(p.f[0](arb(-1)))
    def ball(res,scal,pbl,PP,len_):                      # smallest self-map radii of the Newton iteration, contraction checked
        ra=rh=zero
        for _ in range(60):
            q=res+ra*rh+len_*rh*rh; ra2=U((scal+K*q)/pbl); rh2=U(K*q+PP*ra2)
            if bool(ra2<=ra) and bool(rh2<=rh): break
            ra,rh=U(ra2*arb('1.0001')),U(rh2*arb('1.0001'))
        else: raise ArithmeticError('no Newton ball')
        qn=ra*rh+len_*rh*rh; assert bool(2*K*qn/pbl<ra) and bool(2*K*qn*(1+PP/pbl)<rh); return ra,rh
    len_=1-2*ba+2*d0
    ra0,rh0=ball(eps1,eps2,lo(pb-K*eps4),U(Pm+K*eps4),len_); R.update(ra0=ra0,rh0=rh0)
    pr(' (A0) at b~ exactly: |a_b~-a~| <=',s(ra0,3),' |h_b~-h~| <=',s(rh0,3))
    resB=U(eps1+eps2*(1+a)+(Hm*(c1hi*d0*d0/2+eps2*d0)).max(d0*sl_hi)); scB=U(eps2+c1hi*d0)
    gp=d0*(Pm*Hm+2*Pm*TVh)+d0*d0*Pm*c1hi; Pe=U(K*(eps4+eps2+gp)); pbB=lo(pb-d0*Lp-Pe); raB,rhB=ball(resB,scB,pbB,U(Pm+Pe),len_); rH=U(rhB+c1hi*d0+eps2); assert bool(rH<=rho) and bool(raB<=rho)
    pr(' (A) window d0=%s: |a_b-a~| <='%s(d0,3),s(raB,4),' |h_b-h~| <=',s(rH,4),'  p_b(b) >=',s(pbB))
    # E=h_b-h~ : |E'|<=(rH(2TVh+TE)+raB L+eps1')/am off the gap, |E'|<=L+Li on the gap (length<=d0), Li=(Hm+rH)(TVh+TE)/am >= sup|h_b'| ; solve for TE=TV(E)
    am=a-raB; den=1-rH/am-d0*(Hm+rH)/am; assert bool(den>0)
    TE=U((rH+eps2+jh+(2*rH*TVh+raB*L+eps1p)/am+d0*(L+(Hm+rH)*TVh/am))/den); Ef1=U(rH*(2*TVh+TE)); c1B=lo((sl_lo-Ef1)/(a+raB)); c1hB=U((sl_hi+Ef1)/am); assert bool(c1B>0)
    def werr(ra,rh_,dd): return U(Kt*(eps3+ra*Wm+2*rh_*(W1+dd*Wm)+dd*Wm*(2*Hm+TVh)))
    rW=werr(raB,rH,d0); rF=U(rW*(H1+rH)+(W1+d0*Wm)*rH+d0*Wm*Hm)
    F=corr(w,h,fmpq(0),b+d0q); _,g=rngPW(F,b-d0q,b+d0q,tol=1e-12); head=lo(1-g[1]-rF); assert bool(head>0) and bool(wmin-rW>0)
    pr(' (B) |w_b-w~| <=',s(rW,4),' |F_b-F~| <=',s(rF,4),'  1-F_b near b >=',s(head),'  slope h_b\' near b in [',s(c1B),',',s(c1hB),']')
    P1e=U(P1+d0*Pm); Cg=U(c1hB*(2*rH+Hm)); PeC=U(K*(eps4+eps2+gp+rH*(1+2*P1e)+raB*Pm)); Gam=U((Pm+PeC)/(c1B-2*K*Cg*d0)); assert bool(c1B-2*K*Cg*d0>0)
    zi=U(PeC+2*K*Cg*Gam*d0); zeta=U(zi*(1-ba+d0)+2*d0*(c1hB*Gam+Pm)); Wt=U(Wm+rW)
    pp=corr(p,p,b,one); V=inner(w,p)+inner(w,pp); c=lo(-V-(rW*(P1e+P1e*P1e/2)+4*d0*Wt*Pm*(1+P1e)+Wt*(zeta*(1+P1e)+zeta*zeta/2)))
    pr(' (C) V~=<w,p+p*p> =',s(V,12),'  zeta',s(zeta,3),'  convexity constant c >=',s(c,6),'   |b1-b2| <= %s |a1-a2|'%s(Gam,5)); assert bool(c>0),'not convex'
    mt=a+h.integral(); R.update(d0=d0,K=K,Kt=Kt,rH=rH,raB=raB,rW=rW,c=c,Gam=Gam,V=V,m=mt,Pm=Pm,TVh=TVh,Hm=Hm,L=L,Wm=Wm,W1=W1,P1=P1,eps=(eps1,eps2,eps3,eps4),c1=(c1B,c1hB),PeC=PeC,Cg=Cg,eps1p=eps1p,eps3p=eps3p,H1=H1,TE=TE,jh=jh,neg=neg)
    R['da']=lo(d0/Gam)          # a covers [a_b~ - da, a_b~ + da] at least
    F0=inner(w,h); rW0=werr(ra0,rh0,zero); G0=U(up(F0-1)+rW0*(H1+rh0)+W1*rh0); R['g']=(1-F0,G0)
    if stationary:
        dA=U(G0/(2*c)); assert bool(dA<R['da']); dB=U(Gam*dA); dd=U(dA*(Pm+PeC)+K*Cg*dB*dB); dd=U(dd.max(c1hB*dB)); Aerr=U(ra0+dA); Herr=U(rh0+dd); Werr=werr(Aerr,Herr,dB); Merr=U(ra0+(1-ba)*rh0); Mlow=U(Merr+G0*G0/(4*c))
        R.update(Aerr=Aerr,Berr=dB,Herr=Herr,Werr=Werr,Merr=Mlow)
        pr(' (D) |1-F_b~(0)| <=',s(G0,3),' => |a*-a~| <=',s(Aerr,3),' |b*-b~| <=',s(dB,3),' |h*-h~| <=',s(Herr,3),' |w*-w~| <=',s(Werr,3),' |m*-m~| <=',s(Mlow,3))
        pr('     a* =',(a+zero.union(Aerr).union(-Aerr)).str(40)); pr('     b* =',(ba+zero.union(dB).union(-dB)).str(40)); pr('     m* =',(mt+zero.union(Mlow).union(-Mlow)).str(50)); m2=(mt+zero.union(Mlow).union(-Mlow)); pr('     m*^2 =',(m2*m2).str(50))
    return R
if __name__=='__main__':
    ctx.prec=500; D=load(); t=time.time()
    for d0 in ((1e-6,2e-5,1e-4) if len(sys.argv)<2 else [float(sys.argv[1])]):
        print('window half-width d0 =',d0); R=certify(D,d0); print('   time %.1f'%(time.time()-t))
