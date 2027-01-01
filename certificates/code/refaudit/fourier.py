# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: rigorous facts on v^ and on the decay of v (arb/acb balls).  All statements are for the exact reference: N,M carry an error ball EB=1e-27
(transfer from (a~,b~,h~,w~), see [refaudit-01] section 3).   usage: fourier.py [decay] [sign] [C]"""
import sys,time; sys.path.insert(0,'code/refaudit')
from lap import *
EB=arb(0,1)*arb(10)**-27; CB=acb(EB,EB)
def decimal_bound(z,side,places=48):
    m,e=map(int,(z.upper() if side>0 else z.lower()).man_exp())
    t=(m<<max(0,e))*10**places; den=1<<max(0,-e)
    n=-((-t)//den) if side>0 else t//den
    assert 0<=side*(n*den-t)<den
    return ('-' if n<0 else '')+str(abs(n)//10**places)+'.'+str(abs(n)%10**places).zfill(places)
def save(**kw):
    """merge certified values (outward decimal endpoints) into data/refaudit/fourier.json"""
    import os
    fn=OUT+'fourier.json'; J=json.load(open(fn)) if os.path.exists(fn) else {}
    enc=lambda v:[decimal_bound(v,-1),decimal_bound(v,1)] if isinstance(v,arb) else v
    J.update({k:enc(v) for k,v in kw.items()}); json.dump(J,open(fn,'w'),indent=1)
def cabs_up(z): return arb(abs(z)).upper()
def cabs_lo(z): return arb(abs(z)).lower()
class VT:
    def __init__(s,n=24):
        s.D=D=load(); s.m,s.N,s.H,s.TN,s.TH,e,eh=setup(D,n,verbose=False); s.a=D.a; s.b=arb(D.b); s.wb=D.w.at(D.b); assert bool(e<arb(10)**-30) and bool(eh<arb(10)**-30),(float(e),float(eh)); s.err_n,s.err_h=float(e),float(eh)
        s.pi=arb.pi()
        # y-polynomials without the factor y:  N=y S0+y^2 N1,  h^=y J
        s.SN=[(X,q.coeffs()[1:] if q.degree()>=1 else [arb(0)]) for X,q in zip(s.TN.X,s.TN.J)]; s.SH=[(X,q.coeffs()[1:]) for X,q in zip(s.TH.X,s.TH.J)]
        s.S0=[(X,c[0]) for X,c in s.SN]; s.N1=[(X,arb_poly(c[1:])) for X,c in s.SN]; s.Jp=[(X,arb_poly(c)) for X,c in s.SH]
        s.mom={}
    def moment(s,f,k,sig):
        """upper bound of int x^k |f| e^{sig x} dx"""
        key=(id(f),k,float(sig))
        if key not in s.mom:
            t=arb(0)
            for q,c,r,u,v in zip(f.f,f.c,f.r,f.P[:-1],f.P[1:]):
                for i in range(8):
                    A,B=arb(-1)+arb(i)/4,arb(-1)+arb(i+1)/4; xb=(arb(c)+arb(r)*B); t+=up(enclose(q,A,B))*xb**k*(arb(sig)*xb).exp()*arb(r)/4
            s.mom[key]=hi(t)
        return s.mom[key]
    def box(s,z0,rad,der=0):
        """enclosures of N and M (and derivatives in z) for |z-z0|<=rad, z0 exact acb: Taylor order 3 with moment remainders"""
        sig=max(0.,-float(z0.real))+float(rad)+1e-9; d=acb(arb(0,1)*arb(rad),arb(0,1)*arb(rad)); out=[]
        if abs(float(z0.real))+abs(float(z0.imag))<1e-3: raise ValueError
        for T,f in ((s.TN,s.N),(s.TH,s.H)):
            t0,t1,t2=T(z0,2); r3=s.moment(f,3,sig)*arb(rad)**3/6; R=acb(arb(0,1)*hi(r3),arb(0,1)*hi(r3)); v0=t0+d*(t1+d*t2/2)+R
            r2=s.moment(f,3,sig)*arb(rad)**2/2; Q=acb(arb(0,1)*hi(r2),arb(0,1)*hi(r2)); out.append((v0+CB,t1+d*t2+Q+CB))
        return out[0][0],s.a+out[1][0],out[0][1],out[1][1]
    def v_box(s,xi,r):                                  # enclosure of v^ and v^' on [xi-r,xi+r]
        N,M,N1,M1=s.box(acb(0,arb(xi)),r); V=N/M; W=(N1*M-N*M1)/(M*M); return 2*V.real,-2*W.imag     # d/dxi = i d/dz ; 2Re(iW)=-2Im W
    def point(s,xi):
        z=acb(0,arb(xi)); N=s.TN(z)[0]+CB; M=s.a+s.TH(z)[0]+CB; return 2*(N/M).real
    def E_box(s,Xi):                                    # E(xi)=xi^2(v^-2 m w(b) sin(b xi)/xi) = -2Re{(N1-S0 J/a)/M} for a ball Xi (xi>=15)
        z=acb(0,Xi); y=1/z; S0=acb(0); N1=acb(0); J=acb(0)
        for (X,c),(X2,q) in zip(s.S0,s.N1):
            e=(-z*X).exp(); S0+=e*c; N1+=e*q(y)
        for X,q in s.Jp: J+=(-z*X).exp()*q(y)
        M=s.a+y*J; return -2*((N1-S0*J/s.a)/M).real
def newton_zero(F,s0):
    s=s0
    for _ in range(12):
        T=F.TH(s,1); s=s-(F.a+T[0])/T[1]; s=acb(s.real.mid(),s.imag.mid())
    return s
def krawczyk(F,s,rad):
    """unique zero of M in the square of half-width rad around s : s-M(s)/c+(1-M'(B)/c)(B-s) inside B"""
    T=F.TH(s,1); c=acb(T[1].real.mid(),T[1].imag.mid()); d=acb(arb(0,1)*arb(rad),arb(0,1)*arb(rad)); N,M,N1,M1=F.box(s,2*float(rad)); K=-(F.a+T[0]+CB)/c+(1-M1/c)*d
    ok=bool(up(K.real)<arb(rad)) and bool(up(K.imag)<arb(rad)); return ok,s+K
def decay(F):
    print('--- decay of v'); s1=newton_zero(F,acb(arb(-0.0399),arb(4.4953))); ok,B=krawczyk(F,s1,arb(10)**-20); assert ok; print(' dominant zero s1 of M: Re =',B.real.str(20),' Im =',B.imag.str(20))
    T=F.TH(s1,1); err=acb(EB*100,EB*100); c1=F.TN(s1)[0]/T[1]+err; print(' residue c1=N(s1)/M\'(s1) =',c1.real.str(15),c1.imag.str(15),' 2|c1| =',(2*abs(c1)).str(15))
    lam1=-B.real; res={}; save(**{'Re s1':B.real,'Im s1':B.imag,'Re c1':c1.real,'Im c1':c1.imag,'2|c1|':2*abs(c1)})
    for sig in (arb(1),arb('1.4')):
        # winding number of M on Re z=-sig ; |M-a|<=TV(h e^{sig u})/|xi| ; tail for |xi|>=Y
        TV=2*sig.exp()/F.a; Y=int(float(TV/F.a))+2; xi=arb(0); st=[(0.0,float(Y))]; boxes=[]; mn=None
        while st:
            u,v=st.pop(); c=(u+v)/2; r=(v-u)/2; N,M,_,_=F.box(acb(-sig,arb(c)),r*1.0001 if c>1e-9 else r)
            if bool(cabs_lo(M)>0) and float(cabs_lo(M))>3*float(max(M.real.rad(),M.imag.rad())): boxes.append((u,v,M)); q=float(cabs_lo(M)); mn=q if mn is None else min(mn,q)
            else: st+=[(u,c),(c,v)]
            assert v-u>1e-5
        boxes.sort(key=lambda t:t[0]); tot=0.; prev=None; chk=arb(0)
        # argument increments between consecutive box centres: quotient of enclosures has positive real part
        for (u,v,M),(u2,v2,M2) in zip(boxes[:-1],boxes[1:]):
            assert abs(v-u2)<1e-12
        args=arb(0); z0=F.a+F.TH(acb(-sig,arb(1e-2)))[0]
        pts=[1e-2]+[v for u,v,M in boxes]; vals=[F.a+F.TH(acb(-sig,arb(t)))[0] for t in pts]
        for A,Bz in zip(vals[:-1],vals[1:]):
            q=Bz/A; assert bool(q.real>0); args+=q.arg() if hasattr(q,'arg') else (q.imag/q.real).atan()
        # on the real axis M(-sig)>0 is real; from xi=0 to 1e-2 the change is < pi/2 as well
        M0=F.a+F.H.integral(); q=vals[0]/(F.box(acb(-sig,arb(1e-2)),1e-2)[1]); assert bool(q.real>0); end=(vals[-1].imag/vals[-1].real).atan(); assert bool(vals[-1].real>0)
        a0=(vals[0].imag/vals[0].real).atan(); total=args+a0-end      # arg from xi=0 to infinity, closing with the principal value end->0 (|M-a|<a beyond Y)
        nz=-(2*total)/(2*F.pi); print(' strip Re s>=-%s: |M|>=%.4f on the line, winding => number of zeros ='%(sig.str(3),mn),nz.str(6)); assert bool(up(nz-2)<arb('0.01'))
        # L2 norm of r e^{sig x}, r=v-2Re(c1 e^{s1 x}) :  (1/pi) int_0^inf |V-c1/(s-s1)-cbar/(s-sbar)|^2 dxi
        s1b=acb(s1.real,-s1.imag); c1b=acb(c1.real,-c1.imag); Yq=400.; I=arb(0); xi=0.0
        while xi<Yq:
            w=0.01 if xi<20 else 0.05
            c=xi+w/2; z0=acb(-sig,arb(c)); Z=acb(-sig,arb(c)+arb(0,1)*arb(w/2*1.0001)); N,M,_,_=F.box(z0,w/2*1.0001) if xi<20 else F.ball(Z); g=N/M-c1/(Z-s1)-c1b/(Z-s1b); I+=arb(w)*hi(abs(g))**2; xi+=w
        TVn=arb(0); nn=F.N
        for q,cc,r in zip(nn.f,nn.c,nn.r):               # TV(n e^{sig x}) <= int |n'+sig n|e^{sig x}+jumps
            g=q.derivative()*arb(1/r)+q*sig
            for i in range(8):
                A,Bb=arb(-1)+arb(i)/4,arb(-1)+arb(i+1)/4; TVn+=up(enclose(g,A,Bb))*(sig*(arb(cc)+arb(r)*Bb)).exp()*arb(r)/4
        TVn+=F.a+F.a*F.m*F.wb*(sig*F.b).exp(); Ct=TVn/(F.a-TV/arb(Yq))+2*up(abs(c1))/(1-arb(5)/Yq); tail=Ct*Ct/arb(Yq); L2=((I+tail)/F.pi).sqrt(); hs=(F.moment2(sig)).sqrt(); Cr=hi(hs*L2/F.a)
        print('   ||r e^{%s x}||_L2(0,inf) <= %.4f (tail part %.3f), hence |r(x)| <= %.4f e^{-%s x} for x>=1'%(sig.str(3),float(hi(L2)),float(hi(tail)),float(Cr),sig.str(3))); res[float(sig)]=Cr
    return s1,B,c1,res
def _ball(F,Z):
    y=1/Z; N=acb(0); J=acb(0)
    for (X,c),(X2,q) in zip(F.S0,F.N1): N+=(-Z*X).exp()*(c+y*q(y))
    for X,q in F.Jp: J+=(-Z*X).exp()*q(y)
    return y*N+CB,F.a+y*J+CB,None,None
def _moment2(F,sig):                                    # int h^2 e^{2 sig u}
    t=arb(0)
    for q,c,r in zip(F.H.f,F.H.c,F.H.r):
        for i in range(16):
            A,B=arb(-1)+arb(i)/8,arb(-1)+arb(i+1)/8; t+=up(enclose(q,A,B))**2*(2*sig*(arb(c)+arb(r)*B)).exp()*arb(r)/8
    return hi(t)
VT.ball=_ball; VT.moment2=_moment2
if __name__=='__main__':
    ctx.prec=600; t0=time.time(); F=VT(); what=sys.argv[1:] or ['decay']
    if 'decay' in what: decay(F); print(' time %.1f'%(time.time()-t0))
def sign_interval(F,u,v,sg):
    """certify sg*v^>0 on [u,v]; returns a certified lower bound of |v^| there and number of boxes"""
    st=[(u,v)]; n=0; mn=None
    while st:
        p,q=st.pop(); c=(p+q)/2; r=(q-p)/2; n+=1
        if c>=10:
            V=None; Z=acb(0,arb(c)+arb(0,1)*arb(r*1.0000001)); N,M,_,_=F.ball(Z) if r<0.05 else (None,)*4
            if N is not None: V=2*(N/M).real
            # mean value form
            if V is not None and not bool(sg*V>0): N,M,N1,M1=F.box(acb(0,arb(c)),r*1.0000001); W=-2*((N1*M-N*M1)/(M*M)).imag; V=F.point(c)+W*arb(0,1)*arb(r*1.0000001)
        else:
            N,M,N1,M1=F.box(acb(0,arb(c)),r*1.0000001) if c>1e-3 else (None,)*4
            V=None
            if N is not None and bool(cabs_lo(M)>0): W=-2*((N1*M-N*M1)/(M*M)).imag; V=F.point(c)+W*arb(0,1)*arb(r*1.0000001)
        if V is not None and bool(sg*V>0): l=float(lo(sg*V)); mn=l if mn is None else min(mn,l); continue
        assert q-p>1e-7,('sign undecided at',c); st+=[(p,c),(c,q)]
    return mn,n
def zero_v(F,x0):
    """certified zero of v^ near x0: monotone on a small box and sign change; returns enclosure and sign of the slope"""
    f=lambda x: F.point(x); 
    a_,b_=x0-1e-3,x0+1e-3; N,M,N1,M1=F.box(acb(0,arb(x0)),1.01e-3); W=-2*((N1*M-N*M1)/(M*M)).imag; assert bool(W>0) or bool(W<0); fa,fb=f(a_),f(b_); assert bool(fa*fb<0)
    A,B_=arb(a_),arb(b_)
    for _ in range(60):
        m=((A+B_)/2).mid(); fm=f(m)
        if bool(fa*fm<0): B_=m
        elif bool(fa*fm>0): A=m
        else: break
    # Retain the old sign bracket and also certify the two boundaries of
    # a new exact dyadic bracket. The full derivative enclosure W must have
    # a fixed strict sign on the original search interval.
    slope=1 if bool(W>0) else -1
    assert bool(slope*f(A)<0) and bool(slope*f(B_)>0)
    assert bool(arb(a_)>=arb(x0)-arb(1.01e-3)) and bool(arb(b_)<=arb(x0)+arb(1.01e-3))
    bits=76; unit=1<<bits
    left=int((arb(a_)*unit).ceil().unique_fmpz()); right=int((arb(b_)*unit).floor().unique_fmpz())
    cache={}
    def test(k):
        if k not in cache:
            v=slope*f(arb(k)/unit)
            cache[k]=-1 if bool(v<0) else (1 if bool(v>0) else 0)
        return cache[k]
    assert test(left)==-1 and test(right)==1
    def locate(sign):
        l,r=left,right
        while r>l+1:
            k=(l+r)//2
            if (test(k)<0 if sign==-1 else test(k)<=0): l=k
            else: r=k
        return l if sign==-1 else r
    L,R=locate(-1),locate(1)
    assert 0<R-L<=1<<(bits-69) and test(L)==-1 and test(R)==1
    a=arb(L)/unit; b=arb(R)/unit
    assert bool(a<B_) and bool(b>A)
    box=a.union(b)
    assert box.contains(a) and box.contains(b)
    return box,slope,(a_,b_),[decimal_bound(a,-1,bits),decimal_bound(b,1,bits)]

def extremum(F,u,v,sg,tol=1e-9):
    """certified max of sg*v^ over [u,v] (float ends): returns enclosure (value) and approximate location"""
    import numpy as np
    xs=np.linspace(u,v,401); ys=[float(sg*F.point(float(x))) for x in xs]; k=int(np.argmax(ys)); lo_,hi_=float(xs[max(k-1,0)]),float(xs[min(k+1,400)])
    g=lambda x:(lambda t:(sg*(t[2]*t[1]-t[0]*t[3])/(t[1]*t[1])).imag*(-2))(F.box(acb(0,arb(x)),1e-30))
    for _ in range(60):
        m=(lo_+hi_)/2
        if float(g(m))>0: lo_=m
        else: hi_=m
    x0=(lo_+hi_)/2; best=sg*F.point(x0); L=float(best); tgt=L+tol
    # certify sg*v^ <= tgt on [u,v]
    st=[(u,v)]; n=0
    while st:
        p,q=st.pop(); c=(p+q)/2; r=(q-p)/2; n+=1; N,M,N1,M1=F.box(acb(0,arb(c)),r*1.0000001)
        if bool(cabs_lo(M)>0):
            W=sg*(-2)*((N1*M-N*M1)/(M*M)).imag
            if bool(sg*F.point(c)+up(W)*arb(r*1.0000001)<tgt): continue
            # monotone box: compare with its ends
            if (bool(W>0) or bool(W<0)) and bool((sg*F.point(p)).max(sg*F.point(q))<tgt): continue
            # concave box containing the critical point: |sg v^ - best| <= sup|W| r is small enough when r tiny
        if q-p<(1e-6 if tol<1e-7 else 1e-8): assert bool(sg*F.point(c)+up(W)*arb(r)<tgt+tol); continue
        st+=[(p,c),(c,q)]
    return best,x0,n
if __name__=='__main__':
    if 'sign' in what:
        print('--- v^'); n0=F.N.integral(); m0=F.a+F.H.integral(); v0=2*n0/m0+EB; print(' v^(0) = 2N(0)/m =',v0.str(18)); save(**{'v^(0)':v0}); wb=F.wb
        import numpy as np
        # approximate zeros by a float scan of the exact formula
        g=[j/20 for j in range(200,3200)]; y=[float(F.point(float(x))) for x in g]; z=[]
        for i in range(len(g)-1):
            if y[i]*y[i+1]<0:
                p,q=float(g[i]),float(g[i+1])
                for _ in range(40):
                    c=(p+q)/2
                    if float(F.point(p))*float(F.point(c))<=0: q=c
                    else: p=c
                z.append((p+q)/2)
        Z=[zero_v(F,x) for x in z]; print(' zeros of v^ in (0,160):',[t[0].str(13) for t in Z])
        # [0,1e-2]: |v^'|<= 2 sup |(N'M-NM')/M^2| with moments
        n1,h1_=F.moment(F.N,1,0.),F.moment(F.H,1,0.); Mlo=m0-h1_*arb('0.01'); B1=2*(n1/Mlo+F.moment(F.N,0,0.)*h1_/Mlo**2); assert bool(v0-B1*arb('0.01')>0); print('   |v^\'| on [0,.01] <=',B1.str(5))
        cuts=[None]+[t[2] for t in Z]; sg=1; lob=[]; u=0.01 if bool(v0-B1*arb('0.01')>0) else None; assert u is not None,'refine near 0'
        for i,t in enumerate(Z):
            mn,n=sign_interval(F,u,t[2][0],sg); left=0. if i==0 else float(Z[i-1][0]); lob.append((left,float(t[0]),sg)); print('  sign %+d on (%.6f,%.6f) certified, boxes %d'%(sg,left,float(t[0]),n),flush=True); u=t[2][1]; sg=-sg
        save(**{'zero %d'%(i+1):t[3] for i,t in enumerate(Z)}); lb=[]
        for l,r,s_ in lob[1:]:
            e,x0,n=extremum(F,l,r,s_); lb.append([l,r,x0]+[decimal_bound(s_*e+arb(0,1)*arb('2e-9'),sign) for sign in (-1,1)]); print('  lobe (%.5f,%.5f): extreme %s at %.6f (boxes %d)   xi*|v^|=%.5f'%(l,r,(s_*e).str(12),x0,n,x0*abs(float(e))),flush=True)
        save(lobes=lb)
        e,x0,n=extremum(F,4.,5.,1,1e-5); save(**{'max v^ on [4,5]':e+arb(0,1)*arb('2e-5'),'argmax v^':x0}); print('  max of v^ on [4,5]:',e.str(14),'at',x0)
        n=0
        for u,v_ in ((.01,4.),(5.,20.)):                  # v^<1 there; with |v^|<=.0431 for xi>=20 and v^<v^(0)+.0033 on [0,.01] the peak is the global maximum
            st=[(u,v_)]
            while st:
                p,q=st.pop(); c=(p+q)/2; r=(q-p)/2; n+=1; N,M,N1,M1=F.box(acb(0,arb(c)),r*1.0000001)
                if bool(cabs_lo(M)>0) and bool(F.point(c)+up(-2*((N1*M-N*M1)/(M*M)).imag)*arb(r*1.0000001)<1): continue
                assert q-p>1e-6; st+=[(p,c),(c,q)]
        print('  v^<1 certified on [.01,4] and [5,20] (boxes %d): the maximum on [4,5] is the global one'%n); save(**{'global max certified':True})
        print(' time %.1f'%(time.time()-t0))
    if 'C' in what:
        print('--- |v^-2 m w(b) sin(b xi)/xi|<=C/xi^2 on xi>=20'); wb=F.wb; a=F.a; m=F.m
        # asymptotic part
        jump=lambda f,k:[ (X,(lambda c:c[k+1] if len(c)>k+1 else arb(0))(q.coeffs())) for X,q in zip(f.X,f.J)]
        S1=jump(F.TN,1); S2=jump(F.TN,2); J0=jump(F.TH,0); J1=jump(F.TH,1); d3=F.N.der().der().der(); d2=F.H.der().der()
        l1=lambda f:F.moment(f,0,0.); s2=sum((up(c) for X,c in S2),arb(0)); A1=s2+l1(d3); A2=sum((up(c) for X,c in J1),arb(0))+l1(d2); A3=2/a+arb(10)**-20; s1_=sum((up(c) for X,c in S1),arb(0)); s0=a+a*m*wb
        print('   jumps of n\' :',[(round(float(X),4),c.str(8)) for X,c in S1 if float(up(c))>1e-9])
        w1b=F.D.w.der().at(F.D.b); lim=2*((m*w1b)**2+(2*m*wb/a**2)**2).sqrt(); print('   limsup amplitude 2 sqrt((m w\'(b))^2+(2 m w(b)/a^2)^2) =',lim.str(12))
        R=lambda xi:2*(A1/(a-A3/xi)+s0*A2/(a*(a-A3/xi))+(s1_+s0/a**2)*A3/(a*(a-A3/xi)))
        for Xi in (400.,600.,1000.,3000.): print('   for xi>=%g: |E|<= %.4f'%(Xi,float(hi(lim+R(arb(Xi))/arb(Xi)))),' remainder const R=%.2f'%float(hi(R(arb(Xi)))))
        import numpy as np
        g=np.arange(20,700,.02); y=np.array([abs(float(F.E_box(arb(float(x))))) for x in g]); k=y.argmax(); print('   float scan: max |E| on [20,700] =',y[k],'at',g[k],'; on [100,700]:',y[g>=100].max()); 
        C=arb(sys.argv[sys.argv.index('C')+1]); Xi=float(sys.argv[sys.argv.index('C')+2]); st=[(20.+i,21.+i) for i in range(int(Xi)-20)]; n=0; assert bool(lim+R(arb(Xi))/arb(Xi)<C)
        while st:
            p,q=st.pop(); c=(p+q)/2; r=(q-p)/2; n+=1
            if r<=0.0625:
                E=F.E_box(arb(c)+arb(0,1)*arb(r*1.0000001))
                if bool(up(E)<C): continue
            assert q-p>1e-6,('fail at',c,float(up(F.E_box(arb(c))))); st+=[(p,c),(c,q)]
        save(C=sys.argv[sys.argv.index('C')+1],limsup=lim)
        print('   CERTIFIED |E(xi)|<= %s for all xi>=20  (boxes %d)  time %.1f'%(C.str(6),n,time.time()-t0))
