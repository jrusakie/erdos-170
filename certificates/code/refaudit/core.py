# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit core: ball-arithmetic (python-flint arb) calculus of piecewise polynomials on EXACT rational partitions.
A PW object = (P, polys): P sorted list of fmpq, polys[i](z) on [P_i,P_{i+1}], z=(x-c_i)/r_i in [-1,1]; the function is 0 outside [P_0,P_last].
corr(f,g)(t)=int f(x)g(x+t)dx is computed EXACTLY (up to ball rounding) as a piecewise polynomial in t by repeated integration by parts:
    int_A^B f(x)g(x+t)dx=[sum_k (-1)^k f^(k)(x) Q_k(x+t)]_A^B ,  Q_k = (k+1)-fold antiderivative of g,
where the end points are 'const' or 'const-t', so every corner contributes one polynomial in t on every cell of the difference partition.
Nothing is imported from other pieces."""
from flint import arb, arb_poly, arb_mat, acb, fmpq, ctx
import bisect, json
def frac(s):
    neg=s.startswith('-'); s=s.lstrip('-'); i,_,f=s.partition('.'); q=fmpq(int(i+f),10**len(f)); return -q if neg else q
def dec(x,d):
    """decimal string with d digits after the point, nearest to the midpoint of the arb x"""
    n=int((arb(x).mid()*arb(10)**d+arb(0.5)).mid().floor().unique_fmpz()); s='-' if n<0 else ''; t=str(abs(n)).rjust(d+1,'0'); return s+t[:-d]+'.'+t[-d:]
def up(x): return arb(x).abs_upper()                    # exact arb >= |x|
def hi(x): return arb(x).upper()
def lo(x): return arb(x).lower()
def fl(x): return float(arb(x).mid())
class PW:
    def __init__(s,P,polys):
        s.P=list(P); s.f=[q if isinstance(q,arb_poly) else arb_poly(q) for q in polys]; assert len(s.f)==len(s.P)-1
        s.c=[(u+v)/2 for u,v in zip(s.P[:-1],s.P[1:])]; s.r=[(v-u)/2 for u,v in zip(s.P[:-1],s.P[1:])]; s.F=[fl(arb(q)) for q in s.P]
    def piece(s,q):                                     # index of the piece containing the exact rational q (right piece at a break)
        i=bisect.bisect_right(s.P,q)-1; return min(max(i,0),len(s.f)-1) if s.P[0]<=q<=s.P[-1] else None
    def at(s,q,side=1):                                 # value at an exact rational; side=+1/-1 selects the one-sided limit
        i=s.piece(q)
        if i is None: return arb(0)
        if side<0 and i>0 and q==s.P[i]: i-=1
        return s.f[i](arb((q-s.c[i])/s.r[i]))
    def der(s): return PW(s.P,[q.derivative()*arb(1/r) for q,r in zip(s.f,s.r)])
    def scale(s,k): return PW(s.P,[q*k for q in s.f])
    def integral(s):
        t=arb(0)
        for q,r in zip(s.f,s.r): I=q.integral(); t+=arb(r)*(I(arb(1))-I(arb(-1)))
        return t
    def restrict(s,P):                                  # re-expand on another partition P (refinement or sub-interval); 0 where s vanishes
        out=[]
        for u,v in zip(P[:-1],P[1:]):
            c,r=(u+v)/2,(v-u)/2; i=s.piece(c)
            if i is None: out.append(arb_poly([0])); continue
            assert s.P[i]<=u and v<=s.P[i+1],'not a refinement'
            out.append(s.f[i](arb_poly([arb((c-s.c[i])/s.r[i]),arb(r/s.r[i])])))
        return PW(P,out)
    def reflect(s): return PW([-q for q in s.P[::-1]],[arb_poly([ (a if k%2==0 else -a) for k,a in enumerate(q.coeffs())]) for q in s.f[::-1]])
def merge(*Ps):
    return sorted(set(q for P in Ps for q in P))
def clip(P,a,b): return sorted(set([a,b]+[q for q in P if a<q<b]))
def binop(f,g,op,P=None):
    P=P or merge(f.P,g.P); F,G=f.restrict(P),g.restrict(P); return PW(P,[op(u,v) for u,v in zip(F.f,G.f)])
def add(f,g,k=1,P=None): return binop(f,g,lambda u,v:u+v*k,P)
def mul(f,g,P=None): return binop(f,g,lambda u,v:u*v,P)
def inner(f,g):
    P=clip(merge(f.P,g.P),max(f.P[0],g.P[0]),min(f.P[-1],g.P[-1])); return mul(f,g,P).integral()
def const(k,a,b): return PW([a,b],[arb_poly([k])])
def even(f):                                            # even extension of a function given on [b,X], b>0 (zero on (-b,b))
    r=f.reflect(); return PW(r.P+f.P,r.f+[arb_poly([0])]+f.f)
def difference_cells(f,g,lo_,hi_):
    return clip([q-p for p in f.P for q in g.P],lo_,hi_)
class Corners:
    """precomputed corner polynomials for corr(f,g)"""
    def __init__(s,f,g):
        s.f,s.g=f,g; one=arb(1)
        s.D=[]
        for q in f.f:
            L=[q]
            while L[-1].degree()>=1: L.append(L[-1].derivative())
            s.D.append(L)
        nk=max(len(L) for L in s.D)
        s.Q=[]
        for q in g.f:
            L=[q.integral()]
            for _ in range(nk-1): L.append(L[-1].integral())
            s.Q.append(L)
        s.De=[[[d(-one) for d in L],[d(one) for d in L]] for L in s.D]; s.Qe=[[[d(-one) for d in L],[d(one) for d in L]] for L in s.Q]; s.memo={}
    def U(s,i,j,e):                                     # corner x=end e of piece i of f ; polynomial in z_j
        k=('U',i,j,e)
        if k not in s.memo:
            q=arb(s.g.r[j]/s.f.r[i]); w=arb(s.g.r[j]); T=arb_poly([0])
            for m,v in enumerate(s.De[i][e]): T+=s.Q[j][m]*(v*w); w=-w*q
            s.memo[k]=T
        return s.memo[k]
    def V(s,i,j,e):                                     # corner x+t=end e of piece j of g ; polynomial in z_i
        k=('V',i,j,e)
        if k not in s.memo:
            q=arb(s.g.r[j]/s.f.r[i]); w=arb(s.g.r[j]); T=arb_poly([0])
            for m,d in enumerate(s.D[i]): T+=d*(s.Qe[j][e][m]*w); w=-w*q
            s.memo[k]=T
        return s.memo[k]
    def cell(s,u,v):                                    # exact polynomial of corr(f,g) on the t-cell [u,v] (no critical value inside)
        f,g=s.f,s.g; tau,om=(u+v)/2,(v-u)/2; T=arb_poly([0])
        for i in range(len(f.f)):
            for j in range(len(g.f)):
                A1,A2=f.P[i],g.P[j]-tau; B1,B2=f.P[i+1],g.P[j+1]-tau
                if min(B1,B2)<=max(A1,A2): continue
                for (x1,x2,e,sg) in ((B1,B2,1,1),(A1,A2,0,-1)):
                    inner_=(x1<x2) if e==1 else (x1>x2)  # upper end: min -> x1 if smaller ; lower end: max -> x1 if larger
                    assert x1!=x2
                    if inner_: q=s.U(i,j,e); z0=(x1+tau-g.c[j])/g.r[j]; z1=om/g.r[j]
                    else: q=s.V(i,j,e); z0=(x2-f.c[i])/f.r[i]; z1=-om/f.r[i]
                    T+=q(arb_poly([arb(z0),arb(z1)]))*sg
        return T
def corr(f,g,a,b,cells=None):
    """piecewise polynomial t -> int f(x)g(x+t)dx on [a,b]"""
    C=Corners(f,g); P=cells or difference_cells(f,g,a,b); return PW(P,[C.cell(u,v) for u,v in zip(P[:-1],P[1:])])
# ---------- rigorous ranges ----------
def cheb_l1(q):
    """upper bound of sup_{[-1,1]}|q| : l1 norm of the Chebyshev coefficients"""
    c=q.coeffs(); n=len(c)
    if n==0: return arb(0)
    # monomials -> Chebyshev by Horner in the Chebyshev basis (multiplication by z)
    T=[arb(0)]*(n+1)
    for a in c[::-1]:
        N=[arb(0)]*(n+2)
        for k,v in enumerate(T):
            if k==0: N[1]+=v
            else: N[k+1]+=v/2; N[k-1]+=v/2
        T=N[:n+1]; T[0]+=a
    return hi(sum((up(v) for v in T),arb(0)))
def supnorm(F): 
    m=arb(0)
    for q in F.f: m=m.max(cheb_l1(q))
    return hi(m)
def enclose(q,u,v):
    """enclosure of q([u,v]) by the centred form (u,v exact arb)"""
    c=(u+v)/2; h=(v-u)/2; s=q(arb_poly([c,h])).coeffs()
    if not s: return arb(0)
    rad=arb(0)
    for x in s[1:]: rad+=up(x)
    return s[0]+arb(0,1)*hi(rad)
def rng(q,tol=1e-18,u=-1,v=1):
    """(min, max) of the polynomial q on [u,v] as tight arb enclosures: recursive bisection; monotone pieces are evaluated at their ends"""
    dq=q.derivative(); best=[None,None]; one=[]
    def pt(x):
        y=q(x)
        best[0]=y if best[0] is None else best[0].min(y); best[1]=y if best[1] is None else best[1].max(y)
    st=[(arb(u),arb(v),0)]; loB=[];
    while st:
        a,b,d=st.pop(); pt(a); pt(b); e=enclose(dq,a,b)
        if bool(e>=0) or bool(e<=0): continue
        E=enclose(q,a,b)
        if float((hi(E)-lo(E)))<tol or d>200: loB.append(E); continue
        # discard if it cannot improve
        if bool(lo(E)>=hi(best[0])) and bool(hi(E)<=lo(best[1])): continue
        m=((a+b)/2).mid(); st.append((a,m,d+1)); st.append((m,b,d+1))
    mn,mx=best
    for E in loB:
        mn=mn.min(E); mx=mx.max(E)
    return mn,mx
def rngPW(F,a=None,b=None,tol=1e-18):
    """list of (left,right,min,max) over the pieces, plus global (min,max)"""
    out=[]; G=None
    for i,q in enumerate(F.f):
        if a is not None and F.P[i+1]<=a or b is not None and F.P[i]>=b: continue
        u=arb(-1) if a is None or F.P[i]>=a else arb((a-F.c[i])/F.r[i]); v=arb(1) if b is None or F.P[i+1]<=b else arb((b-F.c[i])/F.r[i])
        mn,mx=rng(q,tol,u,v); out.append((F.P[i],F.P[i+1],mn,mx)); G=(mn,mx) if G is None else (G[0].min(mn),G[1].max(mx))
    return out,G
