# Erdos Problem 170, certificate package.  Piece l1fin: Section 4 and Appendix C; verify.py group(s): localization.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""verify3.py (tag l1fin): complete re-check of Lemma L1, from nothing to the final table.  Fixed binary64 reduction order and independent ball checks.

   verify3.py deep DIR n GDIR [OUT.npz]          chain of DIR, continued by the refinement files GDIR/*.npz (code/l1fin/gen.py) and their final claims GDIR/fin/*.npz
   verify3.py all DIR n FINAL.npz [OUT.npz]      DIR: directory with stage1_K12, p_test1, p_test4, q1, q2, q3, run1, chain_root, chain_n_q (.npz)
                                                 (missing files are looked for in data/local)
Statement checked.  mu>=0 on [0,1], rho=mu o mu~ >= Leb on [-1,1], |mu|^2<=M=2.43677664.  After replacing mu by its reflection if necessary, mu lies in one of the
surviving boxes, and in each of them all the inequalities  "functional >= value"  of the final file hold (the value stored in OUT is the one computed HERE).

What is rigorous and how:
 * windows: [0,v] closed for u=0 and (u,v] for u>0 (an atom at a break point belongs to the cell on its left);
 * cos/sin tables on the grid i/8000 are compared with ball arithmetic (error <=TAU, validated for every frequency);
 * minima over the continuum: end values of the cells minus h^2/8 sup|f''|;
 * float64 rounding: every sum has <2000 terms, so its error is <=2.3e-13*(sum of absolute values); we subtract 1e-12*(1+sum of absolute values), which also covers TAU;
 * hypotheses used by a certificate are replaced by the constants PROVED in the previous steps (never by those of the generator);
 * the state (phase box, ranges of |c_j|^2) is the union of the logged box and the box deduced here, hence never smaller than what has been proved;
 * an 'inf'/'dead' certificate may be multiplied by any factor in (0,1] (its multipliers stay admissible).
The tolerance SAN is only a sanity check between generator and verifier; no deduction depends on it."""
import sys, numpy as np, math, os, time, hashlib; sys.path.insert(0, 'code/lib'); import dataio
from flint import arb, fmpq, ctx
sys.path.append('code/refaudit')
import reductions as rb
ctx.prec=90
AL=4.49340945790906417530788; M=2.43677664; Sm=(M-2)*(1+1e-14); SQ=(1.56027794204,1.5610178219); PI=math.pi; TAU=1e-13; SAN=2e-5
_a=arb(AL); K0a=2-2*_a.sin()/_a; assert arb(fmpq(156027794204,10**11))**2<K0a and arb(fmpq(15610178219,10**10))**2>arb(fmpq(243677664,10**8))
assert _a/2<arb.pi() and (_a/2).sin()*arb(fmpq(12819,10**4))>1 and abs((arb(fmpq(243677664,10**8))-K0a).mid()-arb(M-(2-2*rb.nearest('sin',AL)/AL)))<1e-14
K0=2-2*rb.nearest('sin',AL)/AL; eps0=M-K0+1e-12
FINE=8000; x=np.arange(FINE+1)/FINE; h=1/FINE; mid=(x[1:]+x[:-1])/2; PAD=1e-11; Z=np.zeros(FINE)
def grid(q): assert abs(q*4000-round(q*4000))<1e-6,q; return q
# ---------- functions:  (left end values, right end values, bound of |second derivative|, bound of |f|) on the cells
def win(u,v,c): grid(u);grid(v); w=c*((mid>u)&(mid<v)); return w,w,0.,abs(c)
ZERO=(Z,Z,0.,0.)
def ratio(xi):
    """upper bound of sup_{0<t<=1}(1-cos xi t)/(1-cos AL t)  (Lemma 1.2)"""
    return (1-rb.nearest('cos',xi))/(1-rb.nearest('cos',AL))*(1+1e-11) if xi<=AL else (xi/AL)**2*(1+1e-11)
def lobe(A,dl,hw,c):
    for q in (dl,hw,c): grid(q)
    w=PI/(2*hw); assert w*dl<PI*(1-1e-9) and c-hw>=dl-1e-9 and c<=1
    Lz=2*(dl-rb.nearest('sin',AL*dl)/AL); v=A*A-ratio(w)*(eps0+Lz)*(1+1e-9); assert v>0; Aw=math.sqrt(v)*(1-1e-12); I=(1+rb.nearest('sin',w*min(hw,1-c+dl)))/w*(1+1e-12)
    on=(np.abs(mid-c)<hw)&(mid>dl); f=lambda y: np.where(on,-Aw*rb.cos(w*(y-c)),0.)
    def g(t): return .5*(np.where((mid>c-dl-hw)&(mid<c-dl),rb.cos(w*(t-c+dl)),0)+np.where((mid>c)&(mid<c+hw),rb.cos(w*(t-c)),0)+((mid>c-dl)&(mid<c)))
    return (f(x[:-1]),f(x[1:]),Aw*w*w,Aw),(g(x[:-1]),g(x[1:]),.5*w*w,.5),-I
_c={}
def build(q):
    """hypothesis q  ->  (f,g,b)  with  int f dmu + int g dsb >= b"""
    if q not in _c:
        k=q[0]
        if k=='low': r=(win(0,q[1],1.),ZERO,q[2])                              # mu[0,d]>=A
        elif k=='up': r=(win(q[1],q[2],-1.),ZERO,-q[3])                        # mu(u,v]<=B
        elif k=='sup': r=(ZERO,win(q[1],q[2],-1.),-q[3])                       # sb(u,v]<=B
        elif k=='lobe': r=lobe(*q[1:])
        elif k=='winp':                                                        # mu[0,x1]>=A, x1<u: (mu|[0,x1])x(mu|(u,v]) has lags in (u-x1,v]
            _,x1,A,u,v=q; assert 0<x1<u<v<=1 and A>0; r=(win(u,v,-A),win(u-x1,v,.5),-(v-u+x1)*(1+1e-12))
        elif k=='cone':                                                        # mu[0,e]>=th mu(u,v]  (side 0) ; mu(1-e,1]>=th mu(1-v,1-u]  (side 1)      (note, 3.2)
            _,sd,e,u,v,th=q; assert 0<e<=1 and 0<=u<v and e+v<=1 and th>=0; w=win(0,e,1.)[0]-th*win(u,v,1.)[0] if sd==0 else win(1-e,1,1.)[0]-th*win(1-v,1-u,1.)[0]; r=((w,w,0.,1.+th),ZERO,0.)
        else: raise ValueError(q)
        _c[q]=r
    return _c[q]
def obj(cl):
    k=cl[0]
    if k=='S': return None
    if k=='steps': w=sum(win(u,v,cl[2]*c)[0] for u,v,c in cl[1]); return (w,w,0.,sum(abs(cl[2]*c) for _,_,c in cl[1])),ZERO
    if k=='mu': return win(*cl[1:]),ZERO
    if k=='sb': return ZERO,win(*cl[1:])
    if k=='tr': xi,p,q=cl[1:]; f=p*rb.cos(xi*(x-.5))+q*rb.sin(xi*(x-.5)); return (f[:-1],f[1:],xi*xi*rb.nearest('hypot',p,q),abs(p)+abs(q)),ZERO
    if k=='N': xi,c=cl[1:]; g=c*rb.cos(xi*x); return ZERO,(g[:-1],g[1:],xi*xi*abs(c),abs(c))
    if k=='p2': u,v,c0,c1,c2=cl[1:]; grid(u); grid(v); on=(mid>u)&(mid<v); f=c0+c1*x+c2*x*x; return (f[:-1]*on,f[1:]*on,2*abs(c2),abs(c0)+abs(c1)+abs(c2)),ZERO
    raise ValueError(cl)
_ok={}
def validate(xi):
    """tables of one frequency against ball arithmetic"""
    if xi in _ok: return
    a=arb(xi); C=rb.cos(xi*(x-.5)); S=rb.sin(xi*(x-.5)); T=rb.cos(xi*x); w=0.
    for i in range(FINE+1):
        s,c=(a*arb(fmpq(2*i-FINE,2*FINE))).sin_cos(); t=(a*arb(fmpq(i,FINE))).cos()
        w=max(w,float(abs(c-arb(C[i])).upper()),float(abs(s-arb(S[i])).upper()),float(abs(t-arb(T[i])).upper()))
    assert w<=TAU,(xi,w); _ok[xi]=w
class Freq:
    """trigonometric tables + a-priori ranges of |c_j|^2 (Lemma 1.3)"""
    def __init__(s,xi):
        s.xi=np.array(xi,float); s.J=len(s.xi); [validate(t) for t in s.xi]; s.k=2*rb.sin(s.xi)/s.xi; s.ap_hi=s.k+Sm+1e-12
        s.ap_lo=np.maximum(np.array([k+K0-2-max(ratio(t)-1,0)*eps0 for k,t in zip(s.k,s.xi)])-1e-11,0)
        s.C=rb.cos(np.outer(s.xi,x-.5)); s.S=rb.sin(np.outer(s.xi,x-.5)); s.T=rb.cos(np.outer(s.xi,x))
STAT={'n':0,'maxA':0.,'maxpad':0.}
def bound(F,lo,hi,Nlo,Nhi,corner,iq,mt,ob,scale=1.):
    """lower bound of int f dmu+int g dsb (ob=(f,g); None: S) over all competitors with arg c_j in [lo,hi] (mod 2pi), |c_j|^2 in [Nlo,Nhi] and the hypotheses iq"""
    J=F.J; sl=1/(np.sqrt(Nhi)+np.sqrt(Nlo)); c0=np.sqrt(Nlo)-sl*Nlo                                    # sqrt(N)>=c0+sl N on [Nlo,Nhi]
    P=np.zeros(J);Q=np.zeros(J);T=np.zeros(J); cm=cs=b=0.; A=G=B=0.                                   # A,G,B: sums of absolute values (for the rounding bound)
    y=mt['mass1']*scale; assert y>=0; cm+=y*(SQ[0]+SQ[1]); cs-=y; b+=y*(2+SQ[0]*SQ[1]); A+=4*y; G+=y; B+=5*y      # (m-m0)(m1-m)>=0, m^2=2+S
    y=mt['bud']*scale; assert y>=0; cs-=y; b-=y*Sm; G+=y; B+=y
    act=np.asarray(mt['act'],int)
    if len(act):
        D=(hi[act]-lo[act])/2+PAD; th=(hi[act]+lo[act])/2; y,yp,ym=[np.asarray(mt[k])*scale for k in('chord','wp','wm')]; assert min(y.min(),yp.min(),ym.min())>=0
        ok=D<PI/2-1e-9; y,yp,ym=y*ok,yp*ok,ym*ok; assert (D>=0).all(); c,sn,cD,sD=rb.cos(th),rb.sin(th),rb.cos(D),rb.sin(D)      # a constraint whose arc became too wide is dropped
        P[act]+=y*c+(yp+ym)*sD*c+(yp-ym)*cD*sn; Q[act]+=y*sn+(yp+ym)*sD*sn-(yp-ym)*cD*c; T[act]-=y*cD*sl[act]; b+=float(rb.total(y*cD*(c0[act]+sl[act]*F.k[act])))
        A+=float(rb.total(2*y+4*(yp+ym))); G+=float(rb.total(y*sl[act])); B+=float(rb.total(y*(np.sqrt(Nhi[act])+sl[act]+1)))
    l=np.asarray(mt['lam'])*scale; assert (l>=0).all(); p=l>1e-290; z2,z3=np.asarray(mt['z2'])*scale,np.asarray(mt['z3'])*scale; z2,z3=np.where(p,z2,0.),np.where(p,z3,0.); l=np.where(p,l,0.)
    T+=l; P+=2*z2; Q+=2*z3; e=(z2[p]**2+z3[p]**2)/l[p]; b-=float(rb.f.dot(l,F.k))+float(rb.total(e)); G+=float(rb.total(l)); A+=2*float(rb.total(np.abs(z2))+rb.total(np.abs(z3))); B+=float(rb.f.dot(l,np.abs(F.k)))+float(rb.total(e))
    l=mt['l5']*scale; assert l>=0
    if l>1e-290: z=mt['z5']*scale; cs+=l; cm+=2*z; b-=2*l+z*z/l; G+=l; A+=2*abs(z); B+=2*l+z*z/l
    st=np.zeros(FINE)
    for ep,u,v in zip(corner,mt['cu'],mt['cv']):
        u,v=u*scale,v*scale; assert u>=0 and v>=0 and 0<ep<=1; grid(ep); st+=u*(mid<ep)+v*(mid>1-ep); q=2*math.sqrt(u*v*ep); b+=q; A+=u+v; B+=q
    Rm=-(cm+rb.vm(P,F.C)+rb.vm(Q,F.S)); Rs=-(cs+rb.vm(T,F.T)); a1,a2=Rm[:-1]-st,Rm[1:]-st; s1,s2=Rs[:-1].copy(),Rs[1:].copy(); dm=float(rb.f.dot(rb.length(P,Q),F.xi**2)); ds=float(rb.f.dot(np.abs(T),F.xi**2))
    if ob is None: s1+=1; s2+=1; G+=1
    else: (f1,f2,d,nf),(g1,g2,e,ng)=ob; a1+=f1;a2+=f2;dm+=d;s1+=g1;s2+=g2;ds+=e; A+=nf; G+=ng
    ex=np.asarray(mt['extra'])*scale; assert len(iq)==len(ex) and (ex>=0).all()
    for i in np.nonzero(ex)[0]:
        y=float(ex[i]); (f1,f2,d,nf),(g1,g2,e,ng),bb=build(iq[i])
        if nf: a1-=y*f1;a2-=y*f2;dm+=y*d;A+=y*nf
        if ng: s1-=y*g1;s2-=y*g2;ds+=y*e;G+=y*ng
        b+=y*bb;B+=y*abs(bb)
    assert np.isfinite([A,G,B,b]).all()
    m1=min(a1.min(),a2.min())-h*h/8*dm*(1+1e-9)-1e-12*(1+A); m2=min(s1.min(),s2.min())-h*h/8*ds*(1+1e-9)-1e-12*(1+G); pad=1e-12*(1+B)
    STAT['n']+=scale==1.; STAT['maxA']=max(STAT['maxA'],A,G,B); STAT['maxpad']=max(STAT['maxpad'],1e-12*(3+A+G+B))
    return b-pad+min(0,m1)*SQ[1]*(1+1e-14)+min(0,m2)*Sm
def kills(F,lo,hi,Nlo,Nhi,corner,iq,mt):
    """margin (>0: the box is empty) of an infeasibility certificate, the multipliers may be scaled down"""
    return max(bound(F,lo,hi,Nlo,Nhi,corner,iq,mt,None,s)-Sm for s in (1.,.1,.01,.001))
class Know:
    """proved statements ; use(q): the hypothesis q with the generator's constant replaced by the best constant proved here (never stronger than what is proved)"""
    def __init__(s,l=()): s.l=[tuple(q) for q in l]; s.m={}
    def low(s,d): return max([p[2] for p in s.l if p[0]=='low' and p[1]<=d+1e-9],default=None)
    def upp(s,k,u,v): return min([p[3] for p in s.l if p[0]==k and p[1]<=u+1e-9 and p[2]>=v-1e-9],default=None)
    def use(s,q):
        q=tuple(q)
        if q in s.m: return s.m[q]
        k=q[0]
        if k=='low': v=s.low(q[1]); r=None if v is None else ('low',q[1],min(q[2],v)); ok=r and r[2]>=q[2]-SAN
        elif k in('up','sup'): v=s.upp(k,q[1],q[2]); r=None if v is None else (k,q[1],q[2],max(q[3],v)); ok=r and r[3]<=q[3]+SAN
        elif k=='lobe': v=s.low(q[2]); r=None if v is None else ('lobe',min(q[1],v))+q[2:]; ok=r and r[1]>=q[1]-SAN
        elif k=='winp': v=s.low(q[1]); r=None if v is None else ('winp',q[1],min(q[2],v))+q[3:]; ok=r and r[2]>=q[2]-SAN
        elif k=='cone':
            _,sd,e,u,v,th=q; B=s.upp('sup',1-e-v,1); r=None if B is None else ('cone',sd,e,u,v,min(th,e/(e+(v-u)+B/2)*(1-1e-12))); ok=r and r[5]>=th-SAN
        else: raise ValueError(q)
        assert ok,('hypothesis not proved',q,r); s.m[q]=r; return r
    def sub(s,iq): return [s.use(q) for q in iq]
    def add(s,cl,v):
        k,u,w,c=cl; s.m={}
        if k=='mu' and c==1. and u==0: s.l.append(('low',w,v))
        elif c==-1.: s.l.append(('up' if k=='mu' else 'sup',u,w,-v))
# ---------- 1. trees with phases of the whole circle (stage 1, p_test, q files)
def tree(f,know,first=False):
    """returns the proved window statement(s) of a branch and bound file"""
    d=load(find(f)); F=Freq(d['xis']); cor=d['corner']; nodes=d['nodes'] if 'nodes' in d else d['r']['nodes']; K=F.J; root=(np.full(K,-PI),np.full(K,PI))
    if first: ineqs=[]; claims={'left':('mu',0,d['dl'],1.),'right':('mu',1-d['dl'],1,1.)}; vals={k:d['A0'] for k in claims}; root[1][0]=0.          # reflection: arg c(xi_1) in [-pi,0]
    elif 'meta' in d:
        ineqs=d['meta']['ineqs']; claims={};vals={}
        for k,(w,v) in d['meta']['claims'].items(): claims[k]=tuple(w) if w[0]=='mu' else ('mu',)+tuple(w); vals[k]=v
    else:
        a=d['args']; A,dl,A2,dl2=map(float,a[3:7]); ineqs=[('low',dl,A)]; claims={'ok':('mu',0,dl2,1.)}; vals={'ok':A2}
        for hw in (.2,.1):
            c=1.0
            while c-hw>=dl-1e-9: ineqs.append(('lobe',A,dl,hw,round(c*4000)/4000)); c-=.05
        if len(a)>9: ineqs.append(('up',0,dl,float(a[9])))
    iq=know.sub(ineqs); ob={k:obj(c) for k,c in claims.items()}; assert (nodes[0]['lo']==root[0]).all() and (nodes[0]['hi']==root[1]).all(); stack=[0]; wm={}; got={}; cnt={}; seen=set()
    while stack:
        i=stack.pop(); assert i not in seen; seen.add(i); n=nodes[i]; kd=n['kind']; cnt[kd]=cnt.get(kd,0)+1
        if kd=='split':
            j,ed=n['j'],n['ed']; assert ed[0]==n['lo'][j] and ed[-1]==n['hi'][j] and (np.diff(ed)>0).all() and len(n['ch'])==len(ed)-1
            for q,c in enumerate(n['ch']): l=n['lo'].copy();u=n['hi'].copy();l[j]=ed[q];u[j]=ed[q+1]; assert (nodes[c]['lo']==l).all() and (nodes[c]['hi']==u).all(); stack.append(c)
        elif kd=='inf': v=kills(F,n['lo'],n['hi'],F.ap_lo,F.ap_hi,cor,iq,n['mult']); assert v>0,(i,v); wm[kd]=min(wm.get(kd,9),v)
        else: v=bound(F,n['lo'],n['hi'],F.ap_lo,F.ap_hi,cor,iq,n['mult'],ob[kd]); assert v>=vals[kd]-SAN; got[kd]=min(got.get(kd,9),v); wm[kd]=min(wm.get(kd,9),v-vals[kd])
    print(f'  {f}: hypotheses',[q for q in iq if q[0]!='lobe'],'nodes',cnt,'smallest margins',{k:float('%.1e'%v) for k,v in wm.items()}); return {k:(claims[k],min(v,vals[k])) for k,v in got.items()}
# ---------- 2. the engine tree (one tree, growing hypotheses)
def engine(f,know):
    d=load(find(f)); F=Freq(d['xis']); cor=d['corner']; K=F.J; nodes={0:(np.full(K,-PI),np.full(K,PI))}; alive={0}; wm={'inf':9.,'claim':9.}; cnt={'inf':0,'claim':0,'split':0}
    for e in d['log']:
        if e[0]=='hyp0': know.sub(e[1])                       # they must be proved
        elif e[0]=='split':
            _,i,j,ed,ch=e; lo,hi=nodes[i]; assert i in alive and ed[0]==lo[j] and ed[-1]==hi[j] and (np.diff(ed)>0).all() and len(ch)==len(ed)-1; cnt['split']+=1
            for q,c in enumerate(ch): l,u=lo.copy(),hi.copy(); l[j]=ed[q];u[j]=ed[q+1]; assert c not in nodes; nodes[c]=(l,u); alive.add(c)
            alive.discard(i)
        elif e[0]=='inf': _,i,iq,mt=e; assert i in alive; v=kills(F,*nodes[i],F.ap_lo,F.ap_hi,cor,know.sub(iq),mt); assert v>0,(i,v); wm['inf']=min(wm['inf'],v); cnt['inf']+=1; alive.discard(i)
        elif e[0]=='claim':
            _,cl,val,iq,mt=e; iq=know.sub(iq); ob=obj(cl); assert set(mt)==alive; v=min(bound(F,*nodes[i],F.ap_lo,F.ap_hi,cor,iq,mt[i],ob) for i in alive); assert v>=val-SAN,(cl,v,val)
            wm['claim']=min(wm['claim'],v-val); cnt['claim']+=len(alive); know.add(cl,min(v,val))
        else: raise ValueError(e[0])
    print(f'  {f}: nodes',len(nodes),cnt,'alive',len(alive),'smallest margins',{k:float('%.1e'%v) for k,v in wm.items()}); return [nodes[i] for i in sorted(alive)],F
# ---------- 3. contraction logs
class State: pass
def arcs_into(R0,R1,l,u):
    """[l,u]+2 pi k with k chosen so that it is best inside [R0,R1]"""
    m=round(((R0+R1)-(l+u))/(4*PI)); return l+2*PI*m,u+2*PI*m
def replay(log,corner,st):
    """st: state that contains all competitors of the piece (lo,hi,Nlo,Nhi,know,F).  Returns the final state, or None if the piece is proved empty."""
    wm=9.; nc=0
    for e in log:
        F=st.F
        if e[0]=='grow':
            xi=np.array(e[1]); k0=F.J; assert (xi[:k0]==F.xi).all(); G=Freq(xi); k=G.J-k0; st.F=G; st.lo=np.r_[st.lo,np.full(k,-PI)]; st.hi=np.r_[st.hi,np.full(k,PI)]; st.Nlo=np.r_[st.Nlo,G.ap_lo[k0:]]; st.Nhi=np.r_[st.Nhi,G.ap_hi[k0:]]; continue
        if e[0]=='dead':
            v=kills(F,st.lo,st.hi,st.Nlo,st.Nhi,corner,st.know.sub(e[1]),e[3]); assert v>0,('dead certificate fails',v); return None,('dead, margin %.2e'%v,nc,wm)
        if e[0]=='empty': raise AssertionError('the log says empty but the box deduced here is not')
        assert e[0]=='step'; _,iq,certs,nlo,nhi,nNlo,nNhi,base=e; iq=st.know.sub(iq); L,H,NL,NH=st.lo.copy(),st.hi.copy(),st.Nlo.copy(),st.Nhi.copy(); know=Know(st.know.l); start={}; J=lambda t:int(np.where(F.xi==t)[0][0])
        for cl,val,mt in certs:
            v=bound(F,st.lo,st.hi,st.Nlo,st.Nhi,corner,iq,mt,obj(cl)); assert v>=val-SAN,(cl[:2],v,val); wm=min(wm,v-val); nc+=1
            if cl[0]=='N':
                j=J(cl[1])
                if cl[2]==1.: NL[j]=max(NL[j],F.k[j]+v-1e-13)                   # v <= int cos dsb = N-k
                else: assert cl[2]==-1.; NH[j]=min(NH[j],F.k[j]-v+1e-13)
            elif cl[0]=='tr':                                                    # v <= Re(c conj(p+iq)) = |c| |p+iq| cos(arg c-t)
                j=J(cl[1]); p,q=cl[2:]; r=rb.nearest('hypot',p,q); assert abs(r-1)<1e-9; t=rb.nearest('atan2',q,p); a0,a1=start.get(j,(st.lo[j],st.hi[j])); w=v/r
                mod=math.sqrt(st.Nlo[j])*(1-1e-15) if w<=0 else math.sqrt(st.Nhi[j])*(1+1e-15)
                if w<=0 and mod<1e-9: continue
                q_=w/mod-1e-15*(1+abs(w/mod))
                if q_>1: L[j],H[j]=1.,0.; continue
                A=rb.nearest('acos',max(-1.,q_))+1e-12; t+=2*PI*round(((a0+a1)/2-t)/(2*PI))
                if a1-a0>=2*PI-1e-9: start[j]=(t-A,t+A); L[j],H[j]=t-A,t+A; continue
                C=[(max(a0,t-A+2*PI*m),min(a1,t+A+2*PI*m)) for m in (-1,0,1)]; C=[c for c in C if c[1]>=c[0]]
                if len(C)==0: L[j],H[j]=1.,0.
                elif len(C)==1: L[j],H[j]=max(L[j],C[0][0]),min(H[j],C[0][1])
            elif cl[0] in('mu','sb'):
                if cl[3]<0 and v>0: return None,('empty box, a mass would be <= %.1e'%(-v/abs(cl[3])),nc,wm)      # -|c| mu(window)>=v>0 is impossible
                know.add(cl,v)
        if (H-L).min()<-1e-12 or (NH-NL).min()<-1e-12: return None,('empty box, depth %.1e'%-min((H-L).min(),(NH-NL).min()),nc,wm)
        full=(H-L)>=2*PI-1e-9; lo2,hi2=np.array(nlo,float),np.array(nhi,float)
        for j in range(F.J):
            if full[j]: lo2[j],hi2[j]=L[j],H[j]; continue
            l,u=arcs_into(lo2[j],hi2[j],L[j],H[j]); assert hi2[j]-lo2[j]>=2*PI-1e-9 or (lo2[j]<=l+SAN and hi2[j]>=u-SAN),('phase',j,lo2[j],hi2[j],l,u); lo2[j],hi2[j]=(min(lo2[j],l),max(hi2[j],u)) if hi2[j]-lo2[j]<2*PI-1e-9 else (l,u)
        assert (nNlo<=NL+SAN).all() and (nNhi>=NH-SAN).all(); know.sub(base); st.lo,st.hi=lo2,hi2; st.Nlo,st.Nhi=np.minimum(nNlo,NL),np.maximum(nNhi,NH); st.know=know
    return st,('survives',nc,wm)
DIR='data/l1fin/bak_K40/'; USED={}
def load(f):
    raw=open(f,'rb').read(); USED[f]=hashlib.sha256(raw).hexdigest(); return dataio.load(f)
def find(f):
    for d in (DIR,):
        if os.path.exists(d+f+'.npz'): return d+f+'.npz'
    raise FileNotFoundError(f)
def first_steps():
    """the four hypotheses of the chain, from nothing"""
    r=tree('stage1_K12',Know(),first=True); A0=min(v for _,v in r.values()); dl=r['left'][0][2]; print('  STEP 0: mu[0,%g]>=%.6f or mu(%g,1]>=%.6f ; reflect: mu[0,%g]>=%.6f'%(dl,A0,1-dl,A0,dl,A0)); k=Know([('low',dl,A0)])
    for f in ('p_test1','p_test4','q1','q2','q3'): cl,v=tree(f,k)['ok']; k.add(cl,v); print('      => ',k.l[-1])
    return k
def chain(n):
    k=first_steps(); alive,F=engine('run1',k); r=load(find('chain_root')); R=r['log'][0]; assert (np.array(R[1])==F.xi).all(); st=State(); st.F=F; lo,hi=np.array(R[2],float),np.array(R[3],float); lo0,hi0=lo.copy(),hi.copy()
    for l,u in alive:                                                                                                            # hull of the surviving boxes (arcs mod 2 pi), never smaller than their union
        for j in range(F.J):
            if hi0[j]-lo0[j]>=2*PI-1e-9: continue
            m=math.floor((l[j]-lo0[j])/(2*PI)+1e-7); a,b=l[j]-2*PI*m,u[j]-2*PI*m; assert a>=lo0[j]-1e-7 and b<=hi0[j]+1e-7; lo[j],hi[j]=min(lo[j],a),max(hi[j],b)
    st.lo,st.hi=lo,hi; st.Nlo,st.Nhi=np.minimum(R[4],F.ap_lo),np.maximum(R[5],F.ap_hi); k.sub(R[6]); st.know=k; S,info=replay(r['log'][1:],r['corner'],st); print('  chain_root:',info,'mean width',float(np.mean(np.delete(S.hi-S.lo,1))))
    P=[load(find(f'chain_{n}_{q}')) for q in range(n)]; ed=np.array(P[0]['ed'],float); J=14; ed[0]=min(ed[0],S.lo[J]); ed[-1]=max(ed[-1],S.hi[J]); assert (np.diff(ed)>0).all() and S.hi[J]-S.lo[J]<2*PI; out=[]
    for q,p in enumerate(P):
        assert p['q']==q and (np.array(p['ed'])[1:-1]==ed[1:-1]).all(); R=p['log'][0]; assert (np.array(R[1])==S.F.xi).all(); s=State(); s.F=S.F; s.lo,s.hi=np.minimum(R[2],S.lo),np.maximum(R[3],S.hi); s.lo[J],s.hi[J]=ed[q],ed[q+1]
        s.Nlo,s.Nhi=np.minimum(R[4],S.Nlo),np.maximum(R[5],S.Nhi); S.know.sub(R[6]); s.know=Know(S.know.l); t=time.time(); s,info=replay(p['log'][1:],p['corner'],s); print(f'  piece {q}:',info[0],'| certificates',info[1],'| worst (here-generator) %.1e'%info[2],'| K',None if s is None else s.F.J,'| %.1fs'%(time.time()-t),flush=True)
        if s is not None: out.append((q,s))
    return out
def descend(q,s,files,key):
    """children of the node 'key' (state s): files whose 'parent' is key; they must be one continuation or a complete partition of one coordinate.  Returns the surviving leaves (name,state)"""
    ch=[f for f in files if os.path.basename(files[f]['parent'])==os.path.basename(key)]
    if not ch: return [(q if key.endswith('chain') else key,s)]
    out=[]; cuts=[files[f]['cut'] for f in ch]
    if len(ch)==1 and cuts[0] is None: parts=[(ch[0],None)]
    else:
        j,ed=cuts[0][0],np.array(cuts[0][1],float); m=len(ed)-1; assert all(c is not None and c[0]==j and (np.array(c[1])==ed).all() for c in cuts) and sorted(c[2] for c in cuts)==list(range(m)) and (np.diff(ed)>0).all(),(key,'incomplete partition',[c[2] for c in cuts])
        a,b=arcs_into(ed[0],ed[-1],s.lo[j],s.hi[j]); assert a>=ed[0]-SAN and b<=ed[-1]+SAN; ed=ed.copy(); ed[0]=min(ed[0],a); ed[-1]=max(ed[-1],b); parts=[(f,(j,ed[files[f]['cut'][2]],ed[files[f]['cut'][2]+1])) for f in sorted(ch,key=lambda f:files[f]['cut'][2])]
    for f,c in parts:
        d=files[f]; z=State(); z.F=s.F; z.lo,z.hi,z.Nlo,z.Nhi=s.lo.copy(),s.hi.copy(),s.Nlo.copy(),s.Nhi.copy(); z.know=Know(s.know.l)
        if c: z.lo[c[0]],z.hi[c[0]]=c[1],c[2]
        t=time.time(); z,info=replay(d['log'],d['corner'],z); print(f'    {os.path.basename(f)}:',info[0],'| certificates',info[1],'| worst (here-generator) %.1e'%info[2],'| K',None if z is None else z.F.J,'| %.1fs'%(time.time()-t),flush=True)
        if z is not None: out+=descend(q,z,files,f)
    return out
def claims_leaf(leaves,files):
    """final claims of the leaves: file FIN_<leaf>.npz with (functional,value,multipliers,hypotheses)"""
    res={}; w=9.; n=0
    for name,s in leaves:
        d=files[name]
        for cl,val,mt,iq in d['claims']: v=bound(s.F,s.lo,s.hi,s.Nlo,s.Nhi,d['corner'],s.know.sub(iq),mt,obj(cl)); assert v>=val-SAN,(name,cl,v,val); w=min(w,v-val); res.setdefault(cl,{})[name]=v; n+=1
    print('  final claims:',len(res),'functionals,',n,'certificates, worst (here-generator) %.1e'%w); return res
def claims(states,f):
    d=load(f); C=d['claims']; assert set(C)==set(q for q,_ in states),(set(C),[q for q,_ in states]); res={}; w=9.
    for q,s in states:
        for cl,val,mt,iq in C[q]: v=bound(s.F,s.lo,s.hi,s.Nlo,s.Nhi,d['corner'],s.know.sub(iq),mt,obj(cl)); assert v>=val-SAN,(q,cl,v,val); w=min(w,v-val); res.setdefault(cl,{})[q]=v
    print('  final claims:',len(res),'functionals,',sum(len(v) for v in res.values()),'certificates, worst (here-generator) %.1e'%w); return res
def footer(t0):
    print('table error of the trigonometric functions (ball arithmetic) <= %.1e for %d frequencies'%(max(_ok.values()),len(_ok)),'| certificates',STAT['n'],'| largest sum of |coefficients| %.1e'%STAT['maxA'],'| time %.0fs'%(time.time()-t0)); print('files read (sha256):',' '.join(f'{os.path.basename(os.path.dirname(f))}/{os.path.basename(f)[:-4]}:{h[:12]}' for f,h in sorted(USED.items()))); print('ALL CHECKS PASSED')
if __name__=='__main__' and sys.argv[1]=='deep':          # verify3.py deep CHAINDIR n GDIR [OUT.npz] : chain + the refinement files GDIR/*.npz + the claims GDIR/fin/*.npz
    import glob; t0=time.time(); DIR=sys.argv[2].rstrip('/')+'/'; n=int(sys.argv[3]); G=sys.argv[4].rstrip('/'); st=chain(n); files={f:load(f) for f in sorted(glob.glob(G+'/*.npz'))}; leaves=[]
    for q,s in st: print('  descendants of piece',q); L=descend(q,s,files,f'chain_{n}_{q}.npz'); leaves+=L
    print('surviving leaves',len(leaves),[os.path.basename(str(l)) for l,_ in leaves]); fin={f:load(G+'/fin/'+os.path.basename(f)) for f,_ in leaves} if os.path.isdir(G+'/fin') else None; r=claims_leaf(leaves,fin) if fin else {}; footer(t0)
    if len(sys.argv)>5: dataio.save(dict(leaves=[l for l,_ in leaves],x0={l:fin[l]['x0'] for l,_ in leaves},claims=r,boxes={l:dict(xi=s.F.xi,lo=s.lo,hi=s.hi,Nlo=s.Nlo,Nhi=s.Nhi,know=s.know.l) for l,s in leaves}), sys.argv[5])
if __name__=='__main__' and sys.argv[1]=='all':
    t0=time.time(); DIR=sys.argv[2].rstrip('/')+'/'; n=int(sys.argv[3]); st=chain(n); print('surviving pieces',[q for q,_ in st]); r=claims(st,sys.argv[4]) if len(sys.argv)>4 else {}
    footer(t0)
    if len(sys.argv)>5: dataio.save(dict(pieces=[q for q,_ in st],claims=r,boxes={q:dict(xi=s.F.xi,lo=s.lo,hi=s.hi,Nlo=s.Nlo,Nhi=s.Nhi,know=s.know.l) for q,s in st}), sys.argv[5])
