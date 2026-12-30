# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: W on [1,X] :  a W(x)+int h(u)W(x-u)du=1 (W even, 0 on (-b,b), =w on [b,1]).  Piecewise polynomial approximant W~ + rigorous residual.
Break points m+kb with their order: orders add under convolution (a function with break of order p behaves like v^(p-1)/(p-1)! there).
S_h={b:2,1:1,1-b:3,...}, S_W={+-b:1,...}.  Output data/refaudit/wext_<X>.json"""
import sys,time; sys.path.insert(0,'code/refaudit')
from data import *
def orders(bf,X,wmax):
    val=lambda q:q[0]+q[1]*bf
    Sh={(0,1):2,(1,0):1}
    while True:
        N=dict(Sh)
        for y,wy in Sh.items():
            for x,wx in Sh.items():
                z=(y[0]-x[0],y[1]-x[1]); w=wx+wy
                if w<=wmax and bf+1e-13<val(z)<1-1e-13 and w<N.get(z,99): N[z]=w
        if N==Sh: break
        Sh=N
    SW={(0,1):1}
    while True:
        N=dict(SW)
        for y,wy in SW.items():
            for s in (1,-1):
                for u,wu in Sh.items():
                    z=(u[0]+s*y[0],u[1]+s*y[1]); w=wu+wy
                    if w<=wmax and bf+1e-13<val(z)<X and w<N.get(z,99): N[z]=w
        if N==SW: break
        SW=N
    return Sh,SW
def point_corr(C,x):
    """corr(f,g)(x) at an arb point x (not critical), C=Corners(f,g)"""
    f,g=C.f,C.g; tot=arb(0); xf=float(x)
    for i in range(len(f.f)):
        if f.F[i+1]+xf<g.F[0]-1e-9 or f.F[i]+xf>g.F[-1]+1e-9: continue
        for j in range(len(g.f)):
            A1,A2=f.P[i],arb(g.P[j])-x; B1,B2=f.P[i+1],arb(g.P[j+1])-x
            up_=arb(B1) if bool(arb(B1)<B2) else B2; lo_=arb(A1) if bool(arb(A1)>A2) else A2
            if bool(up_<=lo_): continue
            assert bool(up_>lo_),'critical point'
            if bool(arb(B1)<B2): tot+=C.U(i,j,1)((arb(B1)+x-arb(g.c[j]))/arb(g.r[j]))
            else: tot+=C.V(i,j,1)((B2-arb(f.c[i]))/arb(f.r[i]))
            if bool(arb(A1)>A2): tot-=C.U(i,j,0)((arb(A1)+x-arb(g.c[j]))/arb(g.r[j]))
            else: tot-=C.V(i,j,0)((A2-arb(f.c[i]))/arb(f.r[i]))
    return tot
def nodes_(n):
    z=[arb.legendre_p_root(n,k).mid() for k in range(n)]; z.sort(key=float); V=arb_mat(n,n,[x**j for x in z for j in range(n)]); return z,V.inv()
def extend(D,X,wmax,n,verbose=True,maxlen=None):
    b=D.b; bf=fl(arb(b)); Sh,SW=orders(bf,X,wmax); pts=sorted(set([fmpq(1),fmpq(X)]+[z[0]+z[1]*b for z in SW if 1<z[0]+z[1]*b<X]))
    ml=maxlen or b*fmpq(9,10); P=[pts[0]]
    for q in pts[1:]:
        k=1
        while (q-P[-1])/k>ml: k+=1
        s0=P[-1]
        for i in range(1,k+1): P.append(s0+(q-s0)*fmpq(i,k))
    z,Vi=nodes_(n); polys=[]; R=PW(D.w.P,D.w.f); t0=time.time()                       # R = W on [b,current]
    ia=1/D.a
    for u,v in zip(P[:-1],P[1:]):
        # reflected W on [-(v-b), -(u-1)]  :  pieces needed only
        lo_,hi_=u-1,v-b; idx=[i for i in range(len(R.f)) if R.P[i+1]>lo_ and R.P[i]<hi_]; Q=PW(R.P[idx[0]:idx[-1]+2],[R.f[i] for i in idx]).reflect(); C=Corners(Q,D.h); c,r=arb((u+v)/2),arb((v-u)/2)
        vals=[((1-point_corr(C,c+r*x))*ia).mid() for x in z]; co=Vi*arb_mat(n,1,vals); q=arb_poly([co[i,0].mid() for i in range(n)]); polys.append(q); R=PW(R.P+[v],R.f+[q])
    W=PW(P,polys)
    if verbose: print('  extend X=%s wmax=%d n=%d pieces %d time %.1f'%(X,wmax,n,len(polys),time.time()-t0),flush=True)
    return W,R,SW
def residual(D,W,R,a=1,b=None,verbose=True):
    """rigorous sup of |a W~+h~*W~-1| on [1,X]; returns PW of the residual"""
    X=W.P[-1]; t0=time.time(); f=R.reflect(); C=Corners(f,D.h); cells=clip([q-p for p in f.P for q in D.h.P]+W.P,fmpq(1),X)
    G=PW(cells,[C.cell(u,v) for u,v in zip(cells[:-1],cells[1:])]); r=add(W.scale(D.a),G,1,cells); r=PW(cells,[q-1 for q in r.f]); e=supnorm(r)
    if verbose: print('  residual on [1,%s] <= %.3e (cells %d) time %.1f'%(X,float(e),len(cells)-1,time.time()-t0),flush=True)
    return r,e
if __name__=='__main__':
    ctx.prec=500; D=load(); X=int(sys.argv[1]); wmax=int(sys.argv[2]); n=int(sys.argv[3])
    W,R,SW=extend(D,X,wmax,n); r,e=residual(D,W,R); ab=arb(D.b); s=lambda x,k=15:arb(x).str(k)
    for q in (fmpq(3,2),fmpq(2),fmpq(5,2),fmpq(3)):
        if q<=X: print('   W(%s) ='%q,s(W.at(q)))
    print('   low order breaks of W:',sorted([(w,round(z[0]+z[1]*fl(ab),5)) for z,w in SW.items() if w<=5]))
    json.dump(dict(X=X,n=n,wmax=wmax,residual=float(e),breaks=[[str(q.p),str(q.q)] for q in W.P],W=[[dec(c,45) for c in (q.coeffs()+[arb(0)]*n)[:n]] for q in W.f]),open(OUT+'wext_%d.json'%X,'w'),indent=0)
