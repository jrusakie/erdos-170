# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: tests of facts.py.   (1) against 100-digit ball arithmetic at random points and next to the breaks ; (2) the defining equations by an independent double
quadrature ; (3) against the independent data code/ref/star_p24.json (own evaluation code) ; (4) the certified constants."""
import sys,time; sys.path.insert(0,'code/refaudit')
import numpy as np, facts as R
import binary64 as det
from fourier import *
from wext import extend
from table import ev_at
def fine(F,x):                                          # float array x -> F(x) in 100 digits, returned as arb list
    out=[]
    for t in x: out.append(ev_at(F,arb(float(t))))
    return out
def cmp_(name,f,F,x,scale=1):
    y=f(x); e=[abs(float(arb(float(u))-v*scale)) for u,v in zip(np.atleast_1d(y),fine(F,abs(x)))]; k=int(np.argmax(e)); return max(e),float(x[k])
if __name__=='__main__':
    ctx.prec=340; t0=time.time(); D=load(); a,b,h,w,p,one=D.a,D.b,D.h,D.w,D.p,D.one; m=a+h.integral(); bf=R.b; rg=det.RepeatableRandom(170); z=fmpq(0); worst={}
    N=int(sys.argv[1]) if len(sys.argv)>1 else 6000
    W,Rw,SW=extend(D,12,13,26,verbose=False); ph=corr(h,h,z,one); Fp=corr(w,h,z,b); K=corr(h,Rw,z,fmpq(11)); Wp=PW([z]+Rw.P,[arb_poly([0])]+Rw.f); Fn=add(Wp.scale(a),K,1,clip(merge(Wp.P,K.P),z,fmpq(11)))
    near=lambda P,lo_,hi_:np.array([float(arb(q))+s*(1./10**k) for q in P for k in range(3,13) for s in (1,-1) if lo_<float(arb(q))+s*(1./10**k)<hi_])
    print('--- (1) max |facts - arb| at %d random points + points at distance 1e-3..1e-12 from every break'%N)
    for name,f,F,lo_,hi_,sc in (('h',R.h,h,bf,1.,1),('w',R.w,w,bf,1.,1),('p',R.p,p,bf,1.,1),('W',R.W,Rw,bf,12.,1),('phi',R.phi,ph,0.,1.,1),('F>0',R.F,Fp,0.,bf,1),('F<0',lambda x,der=0:(-1)**der*R.F(-x,der),Fn,0.,11.,1)):
        G=F; x=np.concatenate([rg.uniform(lo_,hi_,N),near(F.P if len(F.P)<60 else F.P[::7],lo_,hi_)]); row=[]
        for der in range(4):
            if der: G=G.der()
            e,at=cmp_(name,lambda t:f(t,der),G,x); row.append('%.1e (at %.4f)'%(e,at)); worst[name,der]=e
        print('  %-4s'%name,' | '.join('der%d %s'%(d,r) for d,r in enumerate(row)),flush=True)
    x=rg.uniform(0,12,N); V=fine(Rw,np.maximum(x,bf)); e=max(abs(float(arb(float(u))-(1-m*(q if t>=bf else 0)))) for u,q,t in zip(R.v(x),V,x)); print('  v on [0,12]: %.1e'%e); assert e<1e-12
    assert all(worst[k,0]<1e-13 for k in ('h','w','p','W','phi','F>0','F<0')) and all(worst[k,1]<1e-11 for k in ('h','w','W','phi','F>0'))
    # modal part: continuity at X and the renewal equation beyond X
    y=np.linspace(11.2,12,2001); print('  modal sum against the polynomials on [11.2,12]: max diff v %.1e, F(-y) (y in [10.2,11]) %.1e'%(abs(R._modes(y,R._cv,0)-R.v(y)).max(),abs(1-R._modes(y-1,R._cg,0)-R.F(-(y-1))).max()))
    # v^
    ctx.prec=600; VTo=VT(); xs=np.concatenate([rg.uniform(.01,3,150),rg.uniform(3,6,300),4.4953+rg.uniform(-.1,.1,300),rg.uniform(6,60,300),rg.uniform(60,1000,300)]); y=R.vhat(xs); d=np.array([abs(float(arb(float(u))-VTo.point(float(t)))) for u,t in zip(y,xs)])
    for l,u in ((0,3),(3,4),(4,5),(5,6),(6,60),(60,1000)): q=(xs>=l)&(xs<u); print('  vhat on [%g,%g): max abs error %.1e  (max |vhat| %.3g)'%(l,u,d[q].max(),abs(y[q]).max()))
    assert d.max()<1e-10; print('  vhat(0)=',R.vhat(0.),' vhat(-7.3)-vhat(7.3)=',R.vhat(-7.3)-R.vhat(7.3))
    eps=1e-11; bad=0.
    for nm,f in (('h',R.h),('w',R.w),('W',R.W),('phi',R.phi),('F',R.F)):
        for loc,k,J_ in R.BREAKS[nm]: d_=f(loc+eps,k)-f(loc-eps,k); d_=f(loc,k,-1)*-1 if (nm in 'hw' and loc==1.) else d_; bad=max(bad,abs(d_-J_)); print('   break of %-3s at %+.6f order %d: jump %.9f, formula %.9f'%(nm,loc,k,d_,J_))
    assert bad<1e-7
    print('--- (2) defining equations by Gauss-Legendre quadrature split at the true breaks (double)')
    gz,gw=det.nodes(20)
    def quad(f,lo_,hi_,cuts):
        c=np.unique(np.concatenate([[lo_,hi_],[t for t in cuts if lo_<t<hi_]])); c=np.unique(np.concatenate([np.linspace(u,v,int((v-u)/.1)+2) for u,v in zip(c[:-1],c[1:])])); s=0.
        for u,v in zip(c[:-1],c[1:]): s+=det.dot(gw*(v-u)/2,f((u+v)/2+(v-u)/2*gz))
        return s
    A,B=R.a,R.b; Bh=[B,1-B,2*B,1-2*B,3*B,1-3*B,1.]; BW=[k+s*B for k in range(0,13) for s in range(-4,5)]; BW+=[-t for t in BW]
    e1=max(abs(A*R.h(t)+quad(lambda x:R.h(x)*R.h(x+t),B,1-t,Bh+[u-t for u in Bh])-1) for t in rg.uniform(B,1-B,60)); e2=max(abs(A*R.w(x)+quad(lambda t:R.w(t)*(R.h(x-t)+R.h(x+t)),B,1.,Bh+[x-u for u in Bh]+[u-x for u in Bh])-1) for x in rg.uniform(B,1,60))   # h=0 off [b,1]: only t<=x-b contributes to h(x-t)
    e2b=max(abs(A*R.w(x)+quad(lambda t:R.w(t)*(R.h(abs(x-t))+R.h(x+t)),B,1.,Bh+[x-u for u in Bh]+[u-x for u in Bh]+[x+u for u in Bh])-1) for x in rg.uniform(B,1,60)); print("  [kernel check] with h(|x-t|) (both sides of t=x) instead of h(x-t) the residual of the w-equation is %.2f: that version is wrong"%e2b); assert e2b>.1
    e3=max(abs(A*R.W(x)+quad(lambda u:R.h(u)*R.W(x-u),B,1.,Bh+[x-t for t in BW])-1) for x in rg.uniform(1,20,150)); e4=max(abs(A*R.W(x)+quad(lambda u:R.h(u)*R.W(x-u),B,1.,Bh+[x-t for t in BW])-R.F(x)) for x in np.concatenate([rg.uniform(-20,0,150),rg.uniform(0,B,50)]))
    e5=max(abs(quad(lambda x:R.h(x)*R.h(x+t),B,1-t,Bh+[u-t for u in Bh])-R.phi(t)) for t in rg.uniform(0,1-B,80)); print('  a h+h*h-1 on [b,1]: %.1e ; A^T w-1 on [b,1]: %.1e ; W*mu-1 on [1,20]: %.1e ; W*mu-F on [-20,b]: %.1e ; h*h-phi: %.1e'%(e1,e2,e3,e4,e5)); assert max(e1,e2,e3,e4,e5)<1e-12
    e6=max(abs(2*quad(lambda x:R.v(x)*det.cos(t*x),0,400.,sorted(k+s*B for k in range(12) for s in (-2,-1,0,1,2)))-R.vhat(t)) for t in (0.,1.,2.7,4.4953,6.6,13.,23.58)); print('  int_{-400}^{400} v cos - vhat: %.1e'%e6,'(tail bound %.1e)'%(2*1.0606/.03987*np.exp(-.03987*400)))
    print('  sum rules: F(0)-1 = %.1e ; int w-m/2 = %.1e ; w(1)-m/2 = %.1e ; a+int h-m = %.1e'%(quad(lambda t:R.w(t)*R.h(t),B,1.,Bh)-1,quad(R.w,B,1.,Bh)-R.m/2,R.w(1.)-R.m/2,A+quad(R.h,B,1.,Bh)-R.m))
    print('--- (3) comparison with code/ref/star_p24.json (independent data)'); ctx.prec=340; J=json.load(open('code/ref/star_p24.json')); b2,a2=frac(J['b']),frac(J['a']); P={one}; k=1
    while k*b2<1: P.update(q for q in (k*b2,1-k*b2) if q>=b2); k+=1
    P=sorted(P); pol=lambda L:arb_poly([arb(frac(c)) for c in L]); top=P.index(1-b2); H2=PW(P,[pol(L) for L in J['h']]+[arb_poly([1/arb(a2)])]*(len(P)-1-top)); W2=PW(P,[pol(L) for L in J['w']]); D2=PW(P[:top+1],[pol(L) for L in J['hdot']])
    print('  |a-a_ref|=%.1e |b-b_ref|=%.1e'%(abs(float(D.a-arb(a2))),abs(float(arb(D.b-b2)))))
    x=rg.uniform(bf+1e-9,1-1e-9,N)
    for nm,U_,V_ in (('h',h,H2),('w',w,W2),('dh/da',p,D2)): t=x if nm!='dh/da' else x[x<1-bf-1e-9]; print('  max |%s - ref| = %.1e  (100-digit evaluation, %d points)'%(nm,max(abs(float(u-v)) for u,v in zip(fine(U_,t),fine(V_,t))),len(t)))
    print('ALL TESTS PASSED  time %.1f'%(time.time()-t0))
