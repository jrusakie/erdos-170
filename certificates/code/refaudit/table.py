# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: table of certified constants of the exact reference (a*,b*,h*,w*,m*).  Arithmetic: arb balls (500 bits) on the approximants + the transfer
bounds (T1)-(T8) of [refaudit-01] section 3 (all of them evaluated here, all < TR).  Output: data/refaudit/table.json and stdout."""
import sys,time; sys.path.insert(0,'code/refaudit')
from certify import *
from wext import *
def zeros(F,a=None,b=None,wid=1e-22):
    """all zeros (sign changes) of a PW function, certified: list of arb enclosures (x coordinate)"""
    out=[]
    for i,q in enumerate(F.f):
        if a is not None and F.P[i+1]<=a or b is not None and F.P[i]>=b: continue
        u0=arb(-1) if a is None or F.P[i]>=a else arb((a-F.c[i])/F.r[i]); v0=arb(1) if b is None or F.P[i+1]<=b else arb((b-F.c[i])/F.r[i]); dq=q.derivative(); st=[(u0,v0,0)]
        while st:
            u,v,d=st.pop(); E=enclose(q,u,v)
            if bool(E>0) or bool(E<0): continue
            G=enclose(dq,u,v)
            if bool(G>0) or bool(G<0):
                qu,qv=q(u),q(v)
                if bool(qu*qv>0): continue
                if not bool(qu*qv<0): raise ArithmeticError('zero at an end point of a cell')
                while float(v-u)>wid:
                    m=((u+v)/2).mid(); qm=q(m)
                    if bool(qu*qm<0): v=m
                    elif bool(qu*qm>0): u=m
                    else: raise ArithmeticError('undecided')
                x=(u.union(v))*arb(F.r[i])+arb(F.c[i]); out.append(x); continue
            if d>70: raise ArithmeticError('double root?')
            m=((u+v)/2).mid(); st+=[(u,m,d+1),(m,v,d+1)]
    return sorted(out,key=float)
def ev_at(F,x):                                         # value at an arb point (inside one piece)
    i=min(max(bisect.bisect_right(F.F,float(x))-1,0),len(F.f)-1); return F.f[i]((x-arb(F.c[i]))/arb(F.r[i]))
def round_up(v):
    """decimal string with 4 significant digits, >= the ball v (checked in ball arithmetic)"""
    s='%.3e'%float(v)
    while not bool(arb(s)>=arb(v).upper()): m,e=s.split('e'); s='%.3e'%float('%.3fe%s'%(float(m)+0.001,e))
    return s
if __name__=='__main__':
    ctx.prec=500; t0=time.time(); D=load(); a,b,h,w,p,one=D.a,D.b,D.h,D.w,D.p,D.one; ab=arb(b); R=certify(D,1e-6,verbose=False); T={}; TR=arb(10)**-24
    zero=arb(0); Ae,Be,He,We=R['Aerr'],R['Berr'],R['Herr'],R['Werr']; am=a-Ae; Hm,L,TVh,TE,Wm,W1,H1=[R[k] for k in ('Hm','L','TVh','TE','Wm','W1','H1')]
    h1,h2=h.der(),h.der().der(); w1,w2=w.der(),w.der().der(); phi=corr(h,h,fmpq(0),one); ph1,ph2=phi.der(),phi.der().der()
    r1=add(h.scale(a),phi,1,clip(phi.P+h.P,b,one)); e1p,e1pp=supnorm(r1.der()),supnorm(r1.der().der()); Sw=corr(even(w),h,fmpq(0),one); r3=add(w.scale(a),Sw,1,clip(Sw.P+w.P,b,one)); e3p,e3pp=supnorm(r3.der()),supnorm(r3.der().der())
    jmp=lambda F:sum((up(F.f[i+1](arb(-1))-F.f[i](arb(1))) for i in range(len(F.f)-1)),zero); jh,jw=jmp(h),jmp(w); eps2=R['eps'][1]
    sup=lambda F:(lambda g:U(g[1].max(-g[0])))(rngPW(F,tol=1e-9)[1]); M2=sup(h2); D1=sup(w1); D2=sup(w2)
    # ---- transfer bounds
    E1h=U((He*(2*TVh+TE)+Ae*L+e1p)/am); Ls=L+E1h; dE=U(E1h+2*Ls*Be); E1ph=U(He*(2*TVh+TE)); E2ph=U(2*Ls*dE+He*Ls+Hm*E1h+2*(jh+2*eps2)*L); E2h=U((E2ph+Ae*M2+e1pp)/am)
    Wp=Wm+We; E1w=U((He*Wm+Hm*We+Ls*(We+2*Be*Wp)+Wm*dE+e3p+2*Wm*(jh+2*eps2)+Ae*D1)/am)
    E2w=U((Hm*E1w+He*D1+Ls*(E1w+4*Be*D1)+D1*dE+2*(We+Be*D1)*Ls+2*Wm*(E1h+M2*Be)+e3pp+2*jw*L+2*D1*(jh+2*eps2)+Ae*D2)/am)
    EF=U(We*(H1+He)+(W1+Be*Wm)*He+Be*Wm*Hm); EF1=U(Ls*(We+2*Be*Wp)+Wm*dE+He*Wm+Hm*We+2*Wm*(jh+2*eps2)); EF2=U(Ls*(E1w+4*Be*D1)+D1*dE+(We+Be*D1)*Ls+Wm*(E1h+M2*Be)+He*D1+Hm*E1w+2*jw*L+2*D1*(jh+2*eps2))
    X=5; W,Rw,SW=extend(D,X,16,24,verbose=False); rw,eW=residual(D,W,Rw,verbose=False); eW1,eW2=supnorm(rw.der()),supnorm(rw.der().der()); W_1,W_2=W.der(),W.der().der(); jW=jmp(W)+up(W.at(one)-w.at(one,-1))
    _,g=rngPW(W,tol=1e-12); Wx=U(g[1].max(-g[0]).max(Wm)); D1x=U(sup(W_1).max(D1)); D2x=U(sup(W_2).max(D2)); kap=U((H1+He)/am); cc=U((Hm*Be*2*Wp+He*Wx+Ae*Wx+eW)/am); DW=We; k=0
    while k*ab<X-1: DW=U(DW.max(kap*DW+cc)); k+=1
    EW1=U((He*Wx+Hm*DW+2*Hm*DW+4*Be*Wx*Ls+Wx*dE+eW1+2*Wx*(jh+2*eps2)+Ae*D1x)/am); EW2=U((Hm*EW1+He*D1x+Ls*(EW1+8*Be*D1x)+D1x*dE+2*(DW+Be*D1x)*Ls+2*Wx*(E1h+M2*Be)+eW2+4*(jw+jW)*L+2*D1x*(jh+2*eps2)+Ae*D2x)/am)
    tr=dict(E1h=E1h,E2h=E2h,E1phi=E1ph,E2phi=E2ph,E1w=E1w,E2w=E2w,EF=EF,EF1=EF1,EF2=EF2,EW=DW,EW1=EW1,EW2=EW2,Aerr=Ae,Berr=Be,Herr=He,Werr=We)
    print('residual of W~ on [1,%d]: %.2e'%(X,float(eW)))
    print('transfer bounds:',{k:'%.1e'%float(v) for k,v in tr.items()}); D3=[supnorm(q.der()) for q in (h2,w2,W_2)]; print('third derivatives: sup|h\'\'\'|<=%.4g sup|w\'\'\'|<=%.4g sup|W\'\'\'| on [1,5]<=%.4g'%tuple(float(q) for q in D3)); LipAll=U(D2x.max(M2).max(arb(100)).max(D3[0]).max(D3[1]).max(D3[2])); assert all(bool(v+LipAll*Be*10<TR) for v in tr.values())
    def put(k,v,note='',extra=0):
        v=arb(v)+zero.union(TR*(1+extra)).union(-TR*(1+extra)); T[k]=dict(lo=lo(v).str(40,radius=False),hi=hi(v).str(40,radius=False),mid=v.str(20),note=note); print('  %-22s %-40s %s'%(k,v.str(18),note),flush=True); return v
    def pieces(name,F,cuts,note=''):
        cuts=[q for q in cuts]
        for u,v in zip(cuts[:-1],cuts[1:]):
            _,(mn,mx)=rngPW(F,u,v,tol=1e-24); put('%s min [%.5f,%.5f]'%(name,float(arb(u)),float(arb(v))),mn,note); put('%s max [%.5f,%.5f]'%(name,float(arb(u)),float(arb(v))),mx,note)
    eb=b; e1=1-b
    print('--- numbers'); 
    mt=a+h.integral(); pass
    for k,x_,e_ in (('a*',a,Ae),('b*',ab,Be),('m*',mt,R['Merr'])): y_=x_+zero.union(e_).union(-e_); T[k]=dict(lo=lo(y_).str(60,radius=False),hi=hi(y_).str(60,radius=False),mid=y_.str(45),note='certify.py (D)')
    # Retain the original enclosure. Evaluate the mass residual against
    # the adjoint, then independently integrate the signed residual.
    from fractions import Fraction as Q
    def endpoint(x):
        m_,e_=x.man_exp()
        return int(m_)*Q(2)**int(e_)
    def enclosure(u):
        return [endpoint(u.lower()), endpoint(u.upper())]
    _,wm_bounds=rngPW(w,tol=1e-12)
    assert bool(wm_bounds[0]>0)
    # This r1 was built above for the derivative bounds before subtracting 1.
    err=PW(r1.P,[q-1 for q in r1.f])
    sign_integral=inner(w,err)
    assert bool(R['c']>0)
    B={'ra':R['ra0'],'rh':R['rh0'],'W1':R['W1'],'e1':R['eps'][0],
       'e3':R['eps'][2],'e5':up(1-inner(w,h)),'G0':R['g'][1],
       'c':R['c'],'direct':R['Merr'],'length':1-ab}
    rhs={key:endpoint(t.lower() if key=='c' else t.upper()) for key,t in B.items()}
    assert all(v>=0 for v in rhs.values()) and rhs['length']<=1
    ra_,rh_,wt=rhs['ra'],rhs['rh'],rhs['W1']
    tail=wt*(ra_*rh_+rh_**2)+rhs['e5']*ra_+rhs['length']*rhs['e3']*rh_+rhs['G0']**2/(4*rhs['c'])
    dual=wt*rhs['e1']+tail
    assert dual<rhs['direct']
    ml,mr=enclosure(mt)
    il,ir=enclosure(sign_integral)
    assert max(abs(il),abs(ir))<=wt*rhs['e1']
    def directed(v,upwards):
        sign=-1 if upwards else 1
        k=sign*((sign*v*10**84)//1)
        assert k>0
        return f'{k//10**84}.{k%10**84:084d}'
    def interval(l,r):
        assert l<r
        return dict(lo=directed(l,False),hi=directed(r,True))
    mass_bounds=dict(legacy=T['m*'], inputs={k:str(v) for k,v in rhs.items()},
        nominal=[str(ml),str(mr)],signed_integral=[str(il),str(ir)],dual_radius=str(dual),
        tail=str(tail),signed=interval(ml-ir-tail,mr-il+tail))
    box=interval(ml-dual,mr+dual)
    def fixed(v):
        k=v*10**85
        assert k.denominator==1 and k>0
        return f'{int(k)//10**85}.{int(k)%10**85:085d}'
    lb,ub=Q(box['lo']),Q(box['hi'])
    T['m*']=dict(**box,mid='['+fixed((lb+ub)/2)+' +/- '+fixed((ub-lb)/2)+']',
        note='Adjoint residual bound. The original Newton enclosure and signed correction are retained under mass_bounds.')


    for k in ('a*','b*','m*'): print('  ',k,T[k]['mid'])
    put('m*^2',mt*mt); put('1/a',1/a); put('1/a^2',1/a**2); put('1/m',1/mt); put('1-b',1-ab); put('b/a^2',ab/a**2); put("b h'(b+)",ab*h1.at(b))
    print('--- h'); put("h'(b+)",h1.at(b)); beta=put("beta=a h'(b+)",a*h1.at(b)); put("h''(b+)",h2.at(b)); put("h''(1-b-)",h2.at(e1,-1),"= -h'(b+)/a^2 ; h''=0 on (1-b,1)"); print('      check',(h2.at(e1,-1)+h1.at(b)/a**2).str(5))
    pieces("h'",h1,[b,e1]); pieces("h''",h2,[b,e1]); z=zeros(h2,b,e1); assert len(z)==1; ti=z[0]; put("t_i: h''=0",ti,"h convex on [b,t_i], concave on [t_i,1-b]"); put("h'(t_i)=max h'",ev_at(h1,ti)); put("h(t_i)",ev_at(h,ti))
    h3=h2.der(); z3=zeros(h3,b,e1); print('      zeros of h\'\'\':',[x.str(12) for x in z3]); q3=z3[0]; h4=h3.der(); v3=ev_at(h2,q3); mrg=arb(10)**-11; # location of the minimum of h'': |h''-h~''|<=TR moves the minimiser by <= sqrt(4TR/curvature) (h~'' convex near it, larger by >4TR outside)
    dlt=arb(10)**-11; crv=min((lo(enclose(h4.f[i],(q3-dlt-arb(h4.c[i]))/arb(h4.r[i]),(q3+dlt-arb(h4.c[i]))/arb(h4.r[i]))) for i in [bisect.bisect_right(h4.F,float(q3))-1]),key=float); assert bool(crv*dlt**2/2>4*TR) and len(z3)>=1
    put("argmin h''",q3,'location certified to 1e-11 only',extra=arb(10)**13); print("        curvature h'''' near argmin >=",crv.str(6))
    put('int h = m-a',h.integral()); put('int h^2 = phi(0)',inner(h,h)); put("int h'^2",inner(h1,h1)); put('int x h',mul(PW(h.P,[arb_poly([arb(c),arb(r)]) for c,r in zip(h.c,h.r)]),h).integral()); 
    print('--- w'); put('w(b+)',w.at(b)); jj=put('j=a w(b+)',a*w.at(b),'=1-F(b-)'); put('w(1)',w.at(one,-1),'= m/2'); put("w'(b+)",w1.at(b)); put("w'(1-b-)",w1.at(e1,-1)); put("w'(1-b+)",w1.at(e1),"jump of w' at 1-b = -w(b)/a^2"); put("w'(1-)",w1.at(one,-1))
    print('      check jump',(w1.at(e1)-w1.at(e1,-1)+w.at(b)/a**2).str(5)); zw=zeros(w1); assert len(zw)==1; xm=zw[0]; put('argmax w',xm,"w' >0 on [b,.), <0 after"); mw=put('max w',ev_at(w,xm)); put('TV(w;[b,1])',2*ev_at(w,xm)-w.at(b)-w.at(one,-1),'=2max w-w(b)-w(1)')
    z2=zeros(w2); print("      zeros of w'':",[x.str(12) for x in z2]); pieces("w'",w1,[b,e1,one]); pieces("w''",w2,[b,2*b,e1,one]); put("w''(b+)",w2.at(b)); put("w''(2b-)",w2.at(2*b,-1)); put("w''(2b+)",w2.at(2*b),"jump at 2b = -w(b)h'(b+)/a"); put("w''(1-b-)",w2.at(e1,-1)); put("w''(1-b+)",w2.at(e1),"jump at 1-b = +w'(b+)/a^2")
    print('      check jumps',(w2.at(2*b)-w2.at(2*b,-1)+w.at(b)*h1.at(b)/a).str(5),(w2.at(e1)-w2.at(e1,-1)-w1.at(b)/a**2).str(5))
    put('int w',w.integral(),'= m/2'); put('int w^2',inner(w,w)); put('int w h',inner(w,h),'= F(0) = 1')
    print('      ratio w/(1/a-h): at b =',(a*w.at(b)).str(15),'; w(1-b)/(1/a-h(argmax w)) =',(w.at(e1)/(1/a-ev_at(h,xm))).str(8)); put('min w/(1/a-h)',a*w.at(b),'attained at x=b+ (w increasing, 1/a-h decreasing on [b,argmax w]; ratio >= w(1-b)/(1/a-h(argmax w)) after)')
    print('--- phi=h*h, sigma=phi-1'); put("phi'(0+)",ph1.at(fmpq(0)),'= -1/(2a^2)'); put("phi'(b)",ph1.at(b),'= -beta'); put('sigma(0+)',inner(h,h)-1); sg=PW(clip(phi.P,fmpq(0),b),phi.restrict(clip(phi.P,fmpq(0),b)).f); put('int_0^b sigma',sg.integral()-ab,'=(m^2-2-a^2)/2')
    print('      check',(sg.integral()-ab-(mt*mt-2-a*a)/2).str(5)); pieces("phi'",ph1,[fmpq(0),b,e1]); pieces("phi''",ph2,[fmpq(0),b,e1]); put("phi''(0+)",ph2.at(fmpq(0)),"= -int h'^2"); put("phi''(b)",ph2.at(b)); put("phi''(1-b-)",ph2.at(e1,-1),"= h'(b+)/a ; phi''=0 on (1-b,1)")
    put('C: sigma<=C(b-t)',-ph1.at(b),"best constant = beta = lim_{t->b} (sigma concave on (0,b))"); put('sigma>=c(b-t), c',(inner(h,h)-1)/ab,'best constant = sigma(0+)/b (concavity)')
    print('--- F on (0,b)'); F=PW(clip(Sw.P,fmpq(0),b),Sw.restrict(clip(Sw.P,fmpq(0),b)).f); F1,F2=F.der(),F.der().der(); put('F(b-)',F.at(b,-1)); put("F'(0+)",F1.at(fmpq(0))); put("F'(b-)",F1.at(b,-1)); put("F''(0+)",F2.at(fmpq(0))); put("F''(b-)",F2.at(b,-1))
    pieces("F'",F1,[fmpq(0),b]); pieces("F''",F2,[fmpq(0),b]); F3=F2.der(); _,g=rngPW(F3,tol=1e-15); print("      F''' range on (0,b):",g[0].str(10),g[1].str(10)); assert bool(g[0]>0)
    put('best c: 1-F>=c x^2',a*w.at(b)/ab**2,"=(1-F(b-))/b^2, since (1-F)/x^2 is decreasing (F'''>0)"); put('best C: 1-F<=C x^2',-F2.at(fmpq(0))/2,"=-F''(0)/2")
    print("      F'' identities: F''(0)-2w'(1)/a... :",(F2.at(fmpq(0))-(2*w1.at(one,-1)+h1.at(b)*w.at(b)*a*1)/a).str(5))
    print('--- cluster constants'); c0=-a*inner(w,h2); put("c0=int_b^1 w phi''",c0,"= -a int w h''"); wb=w.at(b)*a*h1.at(b); put('w(b)beta',wb); put('w(b)beta/2',wb/2); put('c0/2',c0/2); put('c0/2+w(b)beta/4',c0/2+wb/4); put('c0/2-w(b)beta/4',c0/2-wb/4); put("w'(1-)-a F''(0)",w1.at(one,-1)-a*F2.at(fmpq(0)),'= c0'); print('      check c0:',(c0-w1.at(one,-1)+a*F2.at(fmpq(0))).str(5),' check -aF\'\'(0)/2-c0-w(b)beta/2:',(-a*F2.at(fmpq(0))/2-c0-wb/2).str(5))
    print('--- dh/da and m(a)'); put('p(b+)',p.at(b)); put("b'(a)",-p.at(b)/h1.at(b)); V=R['V']; put('V=<w,p+p*p>',V); put("m''(a*)",-2*V+p.at(b)**2/h1.at(b)*a*w.at(b))
    print('--- W on [1,3]'); W3=[q for q in clip(W.P,one,fmpq(3))]; B=[one,1+b,2-b,2+b,fmpq(3)]
    zc=zeros(W_1,one,fmpq(3)); print("      critical points of W in (1,3):",[x.str(15) for x in zc]); vals=[ev_at(W,x) for x in zc]
    for x,v in zip(zc,vals): put('W crit x=%.6f'%float(x),x); put('W(crit) x=%.6f'%float(x),v)
    put('W(3)',W.at(fmpq(3))); put('W(2)',W.at(fmpq(2))); tv=zero; seq=[w.at(one,-1)]+vals+[W.at(fmpq(3))]
    for u_,v_ in zip(seq[:-1],seq[1:]): tv+=up(v_-u_)
    put('TV(W;[1,3])',tv); put('TV(W;[b,3])',tv+2*ev_at(w,xm)-w.at(b)-w.at(one,-1)); put('TV(W;[0,3])',tv+2*ev_at(w,xm)-w.at(one,-1),'with the jump w(b) at b'); pieces("W'",W_1,B[:2]+[fmpq(3)]); pieces("W''",W_2,B)
    zn=zeros(W,one,fmpq(3)); print('      zeros of W in (1,3):',[x.str(15) for x in zn]); [put('W zero %d'%i,x) for i,x in enumerate(zn)]; put('max v=1-mW on [1,3]',1-mt*min(vals,key=float)); put('min v on [0,3]',1-mt*max(vals+[ev_at(w,xm)],key=float))
    print('--- F on the left: F(-y)=a W(y)+int h(u)W(y+u)du, 0<=y<=4')
    # transfer: W(y+u) with y+u>b has no jump, W' jumps at 1-b and 1+b (sizes w(b)/a^2), h continuous on [b,1]
    J1=U(Wm/am**2); EL0=U(Ae*Wx+(a+H1+He)*DW+He*Wx+8*Hm*Be*Wx); EL1=U(Ae*D1x+(a+H1+He)*EW1+He*D1x+8*Hm*Be*D1x+2*(jW+jw)*Hm); EL2=U(Ae*D2x+(a+H1+He)*EW2+He*D2x+8*Hm*Be*D2x+2*(jW+jw)*Ls+2*(We/am**2+4*Wm*Ae/am**3)*Hm+2*J1*(He+Ls*Be)+arb(10)**-30)
    jj_=sum((up(W_1.f[i+1](arb(-1))-W_1.f[i](arb(1))) for i in range(len(W_1.f)-1) if W_1.P[i+1]!=1+b),zero)+sum((up(w1.f[i+1](arb(-1))-w1.f[i](arb(1))) for i in range(len(w1.f)-1) if w1.P[i+1]!=1-b),zero); EL2=U(EL2+2*Hm*jj_); print('transfer bounds F left:',{'F':'%.1e'%float(EL0),"F'":'%.1e'%float(EL1),"F''":'%.1e'%float(EL2)}); assert all(bool(q+1000*Be<arb(10)**-22) for q in (EL0,EL1,EL2))
    z4=fmpq(4); Kl=corr(h,Rw,fmpq(0),z4); W0=PW([fmpq(0)]+Rw.P,[arb_poly([0])]+Rw.f); Fl=add(W0.scale(a),Kl,1,clip(merge(W0.P,Kl.P),fmpq(0),z4)); l1,l2=Fl.der(),Fl.der().der(); X_=99
    put("F'(0-)",-l1.at(fmpq(0)),extra=X_); put("F''(0-)",l2.at(fmpq(0)),extra=X_); put('F(-b+)',Fl.at(b,-1),extra=X_); put('F(-b-)',Fl.at(b),'jump of F at -b (increasing x) = -a w(b)',extra=X_)
    _,g=rngPW(l2.der(),fmpq(0),b,tol=1e-12); assert bool(g[0]>-arb(10)**-20); _,g2=rngPW(l2,fmpq(0),b,tol=1e-20); print("      d^3/dy^3 F(-y) on (0,b):",g[0].str(5),g[1].str(8),"  F'' on (-b,0):",g2[0].str(12),g2[1].str(12)); put('(1-F)/x^2 at 0-',-l2.at(fmpq(0))/2,'= max on (-b,0)',extra=X_); put('(1-F)/x^2 at -b+',(1-Fl.at(b,-1))/ab**2,'= min on (-b,0)',extra=X_*100)
    _,g=rngPW(Fl,b,z4,tol=1e-24); put('F min [-4,-b]',g[0],extra=X_); put('F max [-4,-b]',g[1],extra=X_)
    json.dump(dict(table=T,mass_bounds=mass_bounds,transfer={k:round_up(v) for k,v in tr.items()},TR='1e-24'),open(OUT+'table.json','w'),indent=1); print('time %.1f'%(time.time()-t0))
