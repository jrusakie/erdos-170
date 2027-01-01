# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: certified modal expansion  v(x)=sum_{j<=J} 2Re(c_j e^{s_j x}) + r(x),  |r(x)|<=C_sig e^{-sig x} for x>=1   (arb/acb balls).
s_j : zeros of M(s)=a+int h e^{-su}du in Re s>-sig ; each one is unique in its box (Krawczyk), the winding number of M on Re s=-sig says there are no others.
c_j=N(s_j)/M'(s_j).  Remainder: Plancherel on Re s=-sig for V-sum of poles, then one step of the renewal equation a r(x)+int h(u)r(x-u)du=0 (x>=1) and Cauchy-Schwarz.
Output data/refaudit/modes.json (used by facts.py)."""
import sys,time; sys.path.insert(0,'code/refaudit')
from fourier import *
import majorant, pathlib
GUESS=[(-0.0398762,4.4952689),(-1.493936,10.851195),(-1.9484,17.170833),(-2.239158,23.473672),(-2.459858,29.766818),(-2.645324,36.05543),(-2.808167,42.343294),(-2.951356,48.632053),(-3.075677,54.921346)]
def strip(F,sig,guess,Yq=700.,verbose=True):
    sg=arb(str(sig)); a=F.a; S=[]; B=[]
    for g in guess:
        s0=newton_zero(F,acb(arb(g[0]),arb(g[1]))); ok,bx=krawczyk(F,s0,arb(10)**-20); assert ok and bool(s0.real>-sg); S.append(s0); B.append(bx)
    for i in range(len(S)):
        for j in range(i): assert bool(abs(B[i].imag-B[j].imag)>1)
    # winding number on Re s=-sig (positive half line; M(conj s)=conj M(s))
    TV=2*sg.exp()/a; Y=int(float(TV/a))+2; assert Y<Yq; st=[(0.0,float(Y))]; vals=[]; mn=None; nb=0
    while st:
        u,v=st.pop(); c=(u+v)/2; r=(v-u)/2; M=F.box(acb(-sg,arb(c)),r*1.0000001)[1] if c>1e-2 else F.a+F.H.integral()*0+_m0(F,sg,v); nb+=1; l=cabs_lo(M)
        if bool(l>0) and float(l)>2*float(max(M.real.rad(),M.imag.rad())): vals.append((u,v)); mn=float(l) if mn is None else min(mn,float(l))
        else: assert v-u>1e-6; st+=[(u,c),(c,v)]
    vals.sort(); pts=[0.]+[v for u,v in vals]; at=lambda t:F.a+(F.TH(acb(-sg,arb(t)))[0] if t>0 else _m0(F,sg,0.)-F.a); ar=arb(0); p=at(0.); first=p
    for (u,v) in vals:                                   # M(box) contains both end values and has an argument range <pi/2, so the principal argument of the quotient is the increment
        n_=at(v); q=n_/p; assert bool(q.real>0); ar+=(q.imag/q.real).atan(); p=n_
    assert bool(p.real>0); end=(p.imag/p.real).atan(); nz=-(ar-end)/F.pi     # beyond Y: |M-a|<a, closes with the principal value ; full line = 2 * half line
    assert bool(up(nz-2*len(S))<arb('0.01')),nz.str(6)
    # residues
    C=[]; err=acb(EB*1000,EB*1000)
    for s0 in S: T=F.TH(s0,1); C.append(F.TN(s0)[0]/T[1]+err)
    # L2 norm on the line, adaptive
    poles=[(s0,c) for s0,c in zip(S,C)]+[(acb(s0.real,-s0.imag),acb(c.real,-c.imag)) for s0,c in zip(S,C)]; I=arb(0); st=[(float(k),float(k+1)) for k in range(int(Yq))]; nI=0
    while st:
        u,v=st.pop(); c=(u+v)/2; r=(v-u)/2; Z=acb(-sg,arb(c)+arb(0,1)*arb(r*1.0000001)); N,M=(F.box(acb(-sg,arb(c)),r*1.0000001) if c<25 and c>1e-2 else (F.ball(Z) if c>=25 else (None,)*4))[:2]; nI+=1
        if N is not None and bool(cabs_lo(M)>0):
            g=N/M
            for s0,cc in poles: g-=cc/(Z-s0)
            f=float(cabs_up(g)); l=float(cabs_lo(g))
            if (f-l)<0.35*f or (v-u)*f*f<2e-6: I+=arb(v-u)*arb(f)**2*arb('1.0000001'); continue
        assert v-u>1e-7; st+=[(u,c),(c,v)]
    TVn=arb(0)
    for q,cc,r in zip(F.N.f,F.N.c,F.N.r):
        g=q.derivative()*arb(1/r)+q*sg
        for i in range(8):
            A,Bb=arb(-1)+arb(i)/4,arb(-1)+arb(i+1)/4; TVn+=up(enclose(g,A,Bb))*(sg*(arb(cc)+arb(r)*Bb)).exp()*arb(r)/4
    TVn+=F.a+F.a*F.m*F.wb*(sg*F.b).exp(); Ct=TVn/(F.a-TV/arb(Yq)); 
    for s0,cc in poles: Ct+=cabs_up(cc)/(1-up(s0.imag)/arb(Yq))
    tail=Ct*Ct/arb(Yq); L2=((I+tail)/F.pi).sqrt(); Cr=hi(F.moment2(sg).sqrt()*L2/F.a)
    if verbose: print(' diagnostic (rounded) Re s>=-%s: %d pairs of zeros, min M estimate %.4f on the line (boxes %d), L2 estimate %.4f (tail %.3f, boxes %d), legacy C estimate %.4f on %s'%(sig,len(S),mn,nb,float(hi(L2)),float(hi(tail)),nI,float(Cr),sig),flush=True)
    value,proof=majorant.proof(F,sg,S,B,C,TVn,F.moment2(sg),Cr,Y=int(Yq))
    if pathlib.Path('cert_details').is_dir():
        with open('cert_details/strip_'+str(sig)+'.json','x') as out:
            json.dump(proof,out,sort_keys=True,separators=(',',':'))
    print(' directed majorant',sig,value,'over',proof['count'],'intervals',flush=True)
    return S,B,C,value
def _m0(F,sg,v):
    """M(-sig+i t) for |t|<=v small: real value at t=0 plus |M'| v"""
    f=F.H; z=acb(-sg,arb(0)); T=F.TH(z)[0]; M=F.a+T; R=F.moment(f,1,float(sg)+1e-6)*arb(v); return M+acb(arb(0,1)*hi(R),arb(0,1)*hi(R))+CB
if __name__=='__main__':
    ctx.prec=600; t0=time.time(); F=VT(); out={}
    for sig,J in ((1.0,1),(1.4,1),(1.7,2),(2.1,3),(3.12,9)):
        S,B,C,Cr=strip(F,sig,GUESS[:J]); out[str(sig)]=dict(J=J,C=Cr)
    for k,(s0,c) in enumerate(zip(B,C)): print('  s_%d = %s %+s i   c_%d = %s %s i   2|c|=%s'%(k+1,s0.real.str(17,radius=False),s0.imag.str(17,radius=False),k+1,c.real.str(15,radius=False),c.imag.str(15,radius=False),(2*abs(c)).str(8,radius=False)))
    json.dump(dict(note='v(x)=sum_{j<=J} 2Re(c_j e^{s_j x})+r, |r|<=C e^{-sig x} for x>=1; certified (arb)',zeros=[[s.real.str(25,radius=False),s.imag.str(25,radius=False)] for s in S],residues=[[c.real.str(20,radius=False),c.imag.str(20,radius=False)] for c in C],remainders=out),open(OUT+'modes.json','w'),indent=1); print('time %.1f'%(time.time()-t0))
