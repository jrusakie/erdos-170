# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: strong convexity of a -> m(a) along the whole branch b in [B0,B1] (arb).  Usage: cover.py B0 B1 d0 part nparts
Each window |b-b_j|<=d0 gets its own approximant (hpsolve at rational b_j) and certify(); consecutive windows overlap and the solutions are glued by the
uniqueness radius of the Newton iteration.  Log: data/refaudit/cover_<part>.log ; one line per window."""
import sys,time; sys.path.insert(0,'code/refaudit')
from certify import *
import hpsolve,hashlib
from opnorm import directed,trace,endpoint
class Dd: pass
def node(b,n=13,digits=46):
    # This entire block generates a proposal. All mathematical tests are applied
    # anew to its exact dyadic coefficients by certify(), including the joins.
    old=ctx.prec
    try:
        ctx.prec=256
        s,A,h,w,p,G,st=hpsolve.solve(b,n,(),digits,verbose=False,want_p=True)
        scale=1<<104
        coeffs=[]
        def pick(q):
            u=q*scale
            v=(u+arb(0.5)).floor().unique_fmpz()
            if v is None or not bool(abs(u-v)<arb('0.499999999')):
                raise ArithmeticError('ambiguous proposal coefficient')
            coeffs.append(int(v))
            return fmpq(int(v),scale)
        def poly(q):
            return arb_poly([arb(pick(z)) for z in (q.coeffs()+[arb(0)]*n)[:n]])
        D=Dd(); D.b=b; D.aq=pick(A); D.a=arb(D.aq); D.P=s.P; D.n=n; D.one=fmpq(1); k=s.top; D.top=k; m=len(s.P)-1-k
        Hp=[poly(q) for q in h.f[:k]]
        Wp=[poly(q) for q in w.f]
        Pp=[poly(q) for q in p.f[:k]]
        D.w=PW(s.P,Wp)
        D.witness=hashlib.sha256(json.dumps([str(b),list(map(str,s.P)),n,104,coeffs],separators=(',',':')).encode()).hexdigest()
    finally:ctx.prec=old
    D.h=PW(s.P,Hp+[arb_poly([1/D.a])]*m)
    D.p=PW(s.P,Pp+[arb_poly([-1/D.a**2])]*m)
    return D
def uniq_radius(R,D):
    K,Pm,PeC=R['K'],R['Pm'],R['PeC']; pbl=lo(D.p.f[0](arb(-1))-PeC-1000*R['d0']); th=arb('0.02')
    assert bool(pbl>0)
    while not bool(2*K*(2-2*arb(D.b))*th*(1+(Pm+PeC)/pbl)<1): th=th*arb('0.8')
    return lo(th)
if __name__=='__main__':
    B0,B1=frac(sys.argv[1]),frac(sys.argv[2]); d0=float(sys.argv[3]); part,np_=int(sys.argv[4]),int(sys.argv[5]); ctx.prec=170
    dq=frac(sys.argv[3]); step=2*dq*fmpq(98,100); N=int(((B1-B0)/step).ceil() if hasattr((B1-B0)/step,'ceil') else float(arb((B1-B0)/step))+1); lo_,hi_=part*N//np_,min(N,(part+1)*N//np_+1)
    log=open(OUT+'cover_%d.log'%part,'w'); prev=None; t=time.time(); cmin=None
    for j in range(lo_,hi_+1):
        b=B0+step*j; assert frac(dec(arb(b),12))==b; D=node(b)
        try: R=certify(D,d0,n=260,verbose=False,stationary=False); ok=True
        except (AssertionError,ArithmeticError) as e: print('FAIL b=%.6f'%float(arb(b)),repr(e),file=log,flush=True); prev=None; continue
        ru=uniq_radius(R,D); glue='first'; edge=None
        if prev is not None:
            D0,R0=prev; dh=supnorm(add(D.h,D0.h,-1)); da=up(D.a-D0.a); glue='glued' if bool(R0['raB']+da<ru) and bool(R0['rH']+dh+10*R0['d0']<ru) and D0.b+dq>=D.b-dq else 'NOT GLUED'
            edge=dict(previous=str(D0.b),da=endpoint(da),dh=endpoint(dh),amargin=endpoint(ru-R0['raB']-da,False),hmargin=endpoint(ru-R0['rH']-dh-10*R0['d0'],False))
        assert glue==('first' if j==lo_ else 'glued')
        trace(dict(kind='window',j=j,b=str(b),d=str(dq),a=str(D.aq),witness=D.witness,edge=edge,ru=endpoint(ru,False),
                   c=endpoint(R['c'],False),K=endpoint(R['K']),da=endpoint(R['da'],False),rH=endpoint(R['rH']),raB=endpoint(R['raB']),gamma=endpoint(R['Gam'])))
        cmin=lo(R['c']) if cmin is None else lo(cmin.min(lo(R['c'])))
        print('b=%.8f a=%.9f m=%.12f m^2=%.9f 1-F(0)=%+.6f c>=%s K<=%s da>=%s rH<=%s %s'%(float(arb(b)),fl(D.a),fl(R['m']),fl(R['m'])**2,fl(R['g'][0]),directed(R['c'],15,False),directed(R['K'],15),directed(R['da'],18,False),directed(R['rH'],18),glue),file=log,flush=True); prev=(D,R)
    print('DONE part',part,'windows',hi_-lo_+1,'min c',directed(cmin,18,False),'time %.0f'%(time.time()-t),file=log,flush=True)
