# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: writes data/refaudit/ref.json = double precision Chebyshev coefficients of h,w,p,W,F,phi on short piece lists (used by facts.py).
Source: the certified arb approximants (approx.json) and the extension W on [1,X] (wext.extend).  For every function the sup distance between the stored
polynomials (before rounding the coefficients to double) and the source is bounded rigorously (arb) and stored as "fit_error"."""
import sys,time; sys.path.insert(0,'code/refaudit')
from fourier import *
from wext import extend,residual
X=12; TOL=1e-19
def to_cheb(q):
    c=q.coeffs(); n=len(c); T=[arb(0)]*(n+1)
    for a in c[::-1]:
        N=[arb(0)]*(n+2)
        for k,v in enumerate(T):
            if k==0: N[1]+=v
            else: N[k+1]+=v/2; N[k-1]+=v/2
        T=N[:n+1]; T[0]+=a
    return T
def compress(F,must,nmax,tol=TOL):
    """merge cells of F (never across the points of must) as long as one polynomial of degree<nmax fits the union to within tol"""
    P=F.P; out=[P[0]]; polys=[]; i=0; worst=0.; must=set(must)
    while i<len(P)-1:
        lim=next((j for j in range(i+1,len(P)) if P[j] in must),len(P)-1); best=None; j=lim
        while j>i:                                       # try the longest union first, then halve
            sub=PW(P[i:j+1],F.f[i:j]); G,e=reduce_(sub,[P[i],P[j]],nmax)
            if float(e)<tol: best=(j,G.f[0],float(e)); break
            j=i+max(1,(j-i)*2//3) if j-i>1 else i
        if best is None: raise ArithmeticError('cell needs a higher degree: %s'%float(e))
        j,q,e=best; out.append(P[j]); polys.append(q); worst=max(worst,e); i=j
    return PW(out,polys),worst
def pack(F,err):
    co=[]
    for q in F.f:
        T=[float(t.mid()) for t in to_cheb(q)]
        while len(T)>1 and abs(T[-1])<2e-20: T.pop()
        co.append(T)
    return dict(breaks=[repr(float(arb(q).mid())) for q in F.P],fit_error='%.1e'%err,cheb=[[repr(t) for t in T] for T in co])
if __name__=='__main__':
    ctx.prec=400; t0=time.time(); D=load(); a,b,h,w,p,one=D.a,D.b,D.h,D.w,D.p,D.one; z=fmpq(0); e1=1-b; m=a+h.integral(); O={}
    W,R,SW=extend(D,X,13,26,verbose=False); r,eW=residual(D,W,R,verbose=False); kap=1.4914; amp=float(eW)*sum(kap**k for k in range(int((X-1)/float(arb(b)))+2))/float(a); print('W on [1,%d]: %d pieces, residual %.2e, rigorous error <= %.2e'%(X,len(W.f),float(eW),amp),flush=True); assert amp<1e-15
    lowW=[z_[0]+z_[1]*b for z_,o in SW.items() if o<=8 and b<z_[0]+z_[1]*b<X]                               # breaks of W with order <=8 are always kept
    G,e=compress(h,[e1],26); O['h']=pack(G,e); print('h',len(G.f),e); G,e=compress(w,[2*b,e1],26); O['w']=pack(G,e); print('w',len(G.f),e); G,e=compress(p,[e1],26); O['p']=pack(G,e); print('p',len(G.f),e)
    G,e=compress(R,[one]+lowW,24,1e-18); O['W']=pack(G,e); print('W',len(G.f),e,flush=True)
    ph=corr(h,h,z,one); G,e=compress(ph,[b,e1],24); O['phi']=pack(G,e); print('phi',len(G.f),e)
    Fp=corr(w,h,z,b); G,e=compress(Fp,[],24); O['Fpos']=pack(G,e); print('F on [0,b]',len(G.f),e)
    K=corr(h,R,z,fmpq(X-1)); Wp=PW([z]+R.P,[arb_poly([0])]+R.f); cells=clip(merge(Wp.P,K.P),z,fmpq(X-1)); Fn=add(Wp.scale(a),K,1,cells); mustF=[b,one]+[q for q in lowW if q<X-1]
    G,e=compress(Fn,mustF,24,1e-18); O['Fneg']=pack(G,e); print('F(-y) on [0,%d]'%(X-1),len(G.f),e,flush=True)
    M=json.load(open(OUT+'modes.json')); ctx.prec=600; VTo=VT(); mod=[]
    for (sr,si),(cr,ci) in zip(M['zeros'],M['residues']):
        s=acb(arb(sr),arb(si)); c=acb(arb(cr),arb(ci)); g=c*(VTo.a+VTo.TH(-s)[0])/VTo.m; mod.append([sr,si,cr,ci,g.real.str(20,radius=False),g.imag.str(20,radius=False)])
    T=json.load(open(OUT+'table.json'))['table']; q=lambda x,k=25: arb(x).str(k,radius=False)
    J=dict(README=["reference (a*,b*,h*,w*,m*) of the minimiser mu*=a delta_0+h dx ; written by code/refaudit/make_ref.py, read by code/refaudit/facts.py",
      "functions: piece i lives on [breaks[i],breaks[i+1]], value = sum_k cheb[i][k] T_k(z), z=(2x-breaks[i]-breaks[i+1])/(breaks[i+1]-breaks[i])",
      "h,w,p=dh/da on [b,1] (0 outside); W on [b,%d] (even, 0 on (-b,b)); phi=h*h on [0,1] (even, 0 beyond 1); Fpos: F on [0,b) (F=1 on [b,inf)); Fneg: y -> F(-y) on [0,%d]"%(X,X-1),
      "modes: [Re s, Im s, Re c, Im c, Re g, Im g]:  v(x)=1-m W(x)=sum 2Re(c e^{s x})+r, 1-F(-x)=sum 2Re(g e^{s x})+r', |r|,|r'|<=%s e^{-3.12 x} (x>=1)"%('%.4f'%M['remainders']['3.12']['C']),
      "certified: constants to all printed digits, see [refaudit-01] ; the polynomials reproduce the exact functions to about 1e-16 (rounding), tested by facts.py"],
      constants=dict(a=q(a,33),b=q(arb(b),33),m=q(m,40),X=X),fun=O,modes=mod,mode_remainder=dict(C=M['remainders']['3.12']['C'],sigma=3.12),table={k:[v['lo'],v['hi']] if 'lo' in v else v['mid'] for k,v in T.items()})
    json.dump(J,open(OUT+'ref.json','w'),indent=0); print('written, time %.1f'%(time.time()-t0))
