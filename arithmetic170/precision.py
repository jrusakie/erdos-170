"""Rational checks on the trial function and the five inverse proposals.

A matrix is recovered at its original working precision only to obtain a
proposal. Its identity is checked before use. The proof uses integer matrix
products and rational bounds on the difference between the exact matrix
and the scaled integer matrix. The two norms and the discretization transfer
are separate estimates. The transfer still presupposes the analytic lemmas.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib
import bisect
import json
import sys
import os
import math
from math import comb
from flint import fmpz_mat, arb_mat, arb, ctx, fmpq as R, fmpq_poly as P

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def read(path):
    return json.loads(path.read_bytes())


def rat(x):
    x=Q(x)
    return R(x.numerator,x.denominator)
def q(x):
    return Q(str(x))
def exact_div(f,g):
    a,b=divmod(f,g)
    assert b.is_zero()
    return a
def variations(v,x):
    seq=[a(x) for a in v if a(x)]
    return sum((p<0)!=(r<0) for p,r in zip(seq,seq[1:]))
def monic_positive_scale(p):
    # The scale must preserve the sign in a Sturm sequence.
    if not p:return p
    lead=abs(p.leading_coefficient())
    return p*(1/lead)
def sturm_odd(d):
    if not d:return dict(flat=True)
    t=P([0,1])
    # Remove endpoint factors and count distinct interior roots of odd
    # multiplicity. A positive point and zero sign changes imply d >= 0.
    interior=d
    endpoints=[]
    for x in (-1,1):
        m=0
        while not interior(x):
            interior=exact_div(interior,t-x);m+=1
        endpoints.append(m)
    g=interior.gcd(interior.derivative())
    f=exact_div(interior,g)
    odd=P([1]);out=P([1]);m=1
    while f.degree()>0:
        common=f.gcd(g)
        layer=exact_div(f,common)
        if m%2:odd*=layer
        out*=layer**m
        f=common;g=exact_div(g,common);m+=1
        assert m<=d.degree()+2
    assert (out*interior.leading_coefficient()==interior*out.leading_coefficient()
            and odd.gcd(odd.derivative()).degree()==0 and odd(-1)*odd(1))
    seq=[monic_positive_scale(odd)]
    if odd.degree():
        seq.append(monic_positive_scale(odd.derivative()))
        while seq[-1].degree()>0:
            rem=divmod(seq[-2],seq[-1])[1]
            assert rem
            seq.append(monic_positive_scale(-rem))
    vl,vr=variations(seq,-1),variations(seq,1)
    assert vl==vr
    sample=next(R(i,d.degree()+1) for i in range(d.degree()+1) if d(R(i,d.degree()+1)))
    assert d(sample)>0 and d(-1)>=0 and d(1)>=0
    return dict(flat=False,endpoints=endpoints,odd_degree=odd.degree(),variation=[vl,vr],
                interior_sample=str(sample),sample_derivative=str(d(sample)))
def bern(poly,l,r):
    t=P([l,r-l])
    pp=P([])
    for v in reversed(poly.coeffs()):
        pp=pp*t+v
    n=max(0,pp.degree())
    weights=[sum((pp[i]*R(comb(k,i),comb(n,i)) for i in range(k+1)),R(0)) for k in range(n+1)]
    assert weights[0]==poly(l) and weights[-1]==poly(r)
    return weights
def enclose(weights,l,r,bound,cells):
    m=max(map(abs,weights))
    assert abs(weights[0])<bound and abs(weights[-1])<bound
    if m<bound:
        cells.append(dict(l=str(l),r=str(r),upper=str(m)))
        return m
    assert r-l>R(1,10**18)
    L=[weights[0]];U=[weights[-1]]
    while len(weights)>1:
        weights=[(a+b)/2 for a,b in zip(weights,weights[1:])]
        L.append(weights[0]);U.append(weights[-1])
    return max(enclose(L,l,(l+r)/2,bound,cells),enclose(U[::-1],(l+r)/2,r,bound,cells))
def geometry(a,b,trial):
    assert Q(trial['a'])==a and Q(trial['b'])==b
    h=trial['h']
    breaks=[R(int(i),int(j)) for i,j in trial['breaks']]
    assert len(breaks)==14 and breaks[0]==rat(b) and breaks[-1]==1 and rat(1-b) in breaks
    assert trial['n']==28 and len(h)==13 and all(len(row)==28 for row in h)
    A=R(1602,10000);B=R(8398,10000)
    assert R(160103,10**6)<rat(b)<R(160297,10**6) and abs(a-Q('.6266'))<Q('1e-6')
    assert rat(b)<A<B<rat(1-b)
    # Exact coefficients in increasing powers of u=3x-3/2.
    f0=P([R(v,1000) for v in (1110,928,-352,-149,50,9)])
    prev=R(0);slopes=[];jumps=[];cells=[];m=R(0);mass=rat(a);segments=0
    for i,(l,r,row) in enumerate(zip(breaks[:-1],breaks[1:],h,strict=True)):
        assert l<r
        p=P(list(map(rat,row))) if l<1-rat(b) else P([1/rat(a)])
        delta=p(-1)-prev
        assert delta>=0 and (i or not delta)
        if i:jumps.append(str(delta))
        prev=p(1)
        slopes.append(sturm_odd(p.derivative()))
        mass+=sum((p[j]*(r-l)/(j+1) for j in range(0,p.degree()+1,2)),R(0))
        centre=(r+l)/2;radius=(r-l)/2
        u=P([3*centre-R(3,2),3*radius])
        target=P([])
        for v in reversed(f0.coeffs()):target=target*u+v
        for start,end,other in ((l,min(A,r),P([])),(max(l,A),min(B,r),target),
                                (max(l,B),r,P([R(15959,10000)]))):
            if start>=end:continue
            co=bern(p-other,(start-centre)/radius,(end-centre)/radius)
            stop=len(cells)
            m=max(m,enclose(co,start,end,R(44,100000),cells))
            assert cells[stop]['l']==str(start) and cells[-1]['r']==str(end)
            segments+=1
    assert len(slopes)==13 and len(jumps)==12 and prev==1/rat(a)
    assert segments==15 and q(cells[0]['l'])==b and q(cells[-1]['r'])==1
    assert all(v['r']==w['l'] for v,w in zip(cells,cells[1:]))
    assert 0<q(m)<Q('4.4e-4')
    return dict(sturm=slopes,jumps=jumps,cells=cells,parts=segments,max_bound=str(m),mass=str(mass))


L=Q("3.454308742695373138")
ulp=Q(1,10**18)
def transform(p,l,r):
    # All coefficients (ascending) of (1+t)^n p((l+r*t)/(1+t)).
    n=len(p)-1
    v=[p[n]]
    for j in range(n-1,-1,-1):
        m=n-j;w=[p[j]*math.comb(m,i) for i in range(m+1)]
        for i,k in enumerate(v):
            w[i]+=k*l;w[i+1]+=k*r
        v=w
    assert v[0]==sum(h*l**i for i,h in enumerate(p))
    assert v[n]==sum(h*r**i for i,h in enumerate(p))
    return v
def cover(cs,left,right):
    # p is h' in the local coordinate z in [-1,1].
    p=[2*i*v/(right-left) for i,v in enumerate(cs) if i]
    n=len(p)-1
    assert n==26
    D=math.lcm(L.denominator,*(x.denominator for x in p))
    w=[int(x*D) for x in p]
    assert all(x*D==y for x,y in zip(p,w,strict=True))
    coverage=[];lower=Q(0);witness=None
    def cell(a,b,den,depth):
        nonlocal lower,witness
        # The integral polynomial has the extra positive factor D*den^n.
        assert depth<=110 and b-a==2
        scale=den**n*D
        g=transform([k*den**(n-i) for i,k in enumerate(w)],a,b)
        assert all(x>=0 for x in g)
        # Subdivide potential maximizers further to obtain a sharp lower witness.
        cap=max(Q(x,math.comb(n,i)*scale) for i,x in enumerate(g))
        if cap<=L and (cap<L-ulp or depth>=35):
            l,r=Q(a,den),Q(b,den)
            v=max(g[0],g[-1])
            if v>lower*scale:
                lower=Q(v,scale);witness=l if v==g[0] else r
            coverage.append((l,r))
        else:
            cell(2*a,a+b,2*den,depth+1)
            cell(a+b,2*b,2*den,depth+1)
    cell(-1,1,1,0)
    assert coverage[0][0]==-1 and coverage[-1][-1]==1 and all(u<v for u,v in coverage)
    assert all(x[1]==y[0] for x,y in zip(coverage,coverage[1:]))
    assert witness is not None and lower==sum(c*witness**i for i,c in enumerate(p))
    return coverage,(lower,witness)
def profile(x):
    a=Q(x['a']);b=Q(x['b']);H=1/a
    grid=[Q(int(r),int(s)) for r,s in x['breaks']]
    assert grid[0]==b and grid[-1]==1 and 1-b in grid and 0<b<1-b
    assert len(x['h'])+1==len(grid)==14 and a>0
    pieces=[];witnesses=[];last=Q(0);J=Q(0)
    for i,arr in enumerate(x['h']):
        u,v=grid[i:i+2]
        assert u<v
        if u>=1-b:
            lo=hi=H
            pieces.append(["flat"])
        else:
            cs=list(map(Q,arr))
            assert len(cs)==28
            coverage,(val,pt)=cover(cs,u,v)
            pieces.append([str(l) for l,_ in coverage]+["1"])
            witnesses.append((val,i,pt))
            lo=sum(c*(-1)**j for j,c in enumerate(cs))
            hi=sum(cs)
        assert 0<=last<=lo<=hi<=H and (i or lo==0)
        J+=abs(lo-last)
        last=hi
    val,idx,pt=max(witnesses)
    assert last==H and 0<J<Q('1e-90') and L-ulp<val<=L
    return a,b,H,J,dict(cells=pieces,derivative_lower=str(val),segment_0=idx,
                          coordinate=str(pt),derivative_upper=str(L),height=str(H),sum_jumps=str(J))


def poly(cs,z):
    y=Q(0)
    for c in reversed(cs):
        y=y*z+c
    return y


S=1<<144
def lines(k):return [json.loads(v) for v in (T/'cert_details'/k).read_text().splitlines()]
def sha(data):return hashlib.sha256(data).hexdigest()
def recover(n,trans,record):
    # Reconstruct the proposal under the original working precision.
    # This is untrusted. Only the exact matrix proof and the SHA-256 matter.
    sys.path[:0]=[str(T/'code/refaudit'),str(T/'code/ref2')]
    import opnorm,opnorm2
    old=Path.cwd()
    try:
        os.chdir(T)
        ctx.prec=300 if n!=600 else 500
        D=opnorm.load()
        assert Q(str(D.aq))==a and Q(str(D.b))==b
        eta_q=(1-D.b)/n
        if n!=600:ctx.prec=96
        dif=[D.h.at(k*eta_q) for k in range(n)]
        plus=[D.h.at(2*D.b+eta_q*k) for k in range(1,2*n)]
        ctx.prec=96
        eta=arb(eta_q) if n==600 else (1-arb(D.b))/n
        def term(i,j):
            d=i-j if trans else j-i
            x=eta*(plus[i+j]+(dif[d] if d>0 else arb(0)))
            if n==600:return ((D.a if i==j else arb(0))+x)
            return (D.a.mid() if i==j else arb(0))+x.mid()
        mat=arb_mat(n,n,[term(i,j) for i in range(n) for j in range(n)])
        X,fingerprint=(opnorm2.trial if n==600 else opnorm.proposal)(mat,n)
        scale=1<<record['bits']
        Z=[int((v*scale).unique_fmpz()) for v in X.entries()]
        raw=b''.join(p.to_bytes(12,'big',signed=True) for p in Z)
        assert len(Z)==n*n and sha(raw)==fingerprint==record['witness']
        return [Z[i*n:(i+1)*n] for i in range(n)],scale,raw
    finally:
        os.chdir(old)
def exact_matrix(n,tr):
    eta=(1-b)/n
    diff={k:math.floor(S*eta*h(k*eta)) for k in range(1-n,n)}
    plus={k:math.floor(S*eta*h(2*b+k*eta)) for k in range(1,2*n)}
    diag=math.floor(S*a)
    return [[diff[(i-j) if tr else (j-i)]+plus[i+j+1]+(diag if i==j else 0)
             for j in range(n)] for i in range(n)]
def calculate(n,tr,W,Z,D):
    assert len(W)==len(Z)==n and all(len(row)==n for row in W+Z)
    A=fmpz_mat(W);X=fmpz_mat(Z)
    xnorm=Q(max(sum(abs(p) for p in row) for row in Z),D)
    M=A*X
    err=Q(max(sum(abs(S*D*(i==j)-int(M[i,j])) for j in range(n)) for i in range(n)),S*D)
    e=err+Q(2*n+1,S)*xnorm
    assert 0<e<Q('0.01')
    top=a.denominator*D
    base=Q(max(sum(abs(top*(i==j)-a.numerator*v) for j,v in enumerate(row)) for i,row in enumerate(Z)),top)
    beta=base+a*xnorm*e/(1-e); k=(1+beta)/a
    rec=dict(tr=tr,n=n,scale_X=D,scale_A=S,defect=e,x_norm=xnorm,base=base,beta=beta,k=k)
    if n==400:
        asserted=Q('1.6385') if tr else Q('2.7690')
        assert beta<asserted
        rec.update(cap=asserted,margin=asserted-beta)
    if n==600:
        assert tr==1 and height==1/a
        H=max(1/a,height)
        rho=eh+2*jump
        tau=(1-b)*(Q(3,2)*L*((1-b)/n)+2*rho)+(H+rho)*((1-b)/n)+32*(1+L+H+rho)*eb
        delta=tau+ea
        assert k*delta<1 and k*(1+cap*delta)<cap
        upper=k/(1-k*delta)
        assert upper<cap==Q('4.3703')
        rec.update(K=upper,cap=cap,margin=cap-upper,tau=tau,delta=delta)
    return rec



def certify(tree,cert,out):
    global T,a,b,ea,eb,eh,height,jump,h,cap
    T=tree
    x=read(T/'data/refaudit/approx.json')
    a,b,height,jump,slope=profile(x)
    shape=geometry(a,b,x)
    assert sum(map(Q,shape['jumps']))==jump
    assert len(shape['sturm'])==13 and sum(k['flat'] for k in shape['sturm'])==2
    table=read(T/'data/refaudit/table.json')
    tr=table['transfer']
    ea,eb,eh=(Q(tr[k]) for k in ('Aerr','Berr','Herr'))
    assert 0<ea<Q('8.48e-34') and 0<eb<Q('1.47e-33') and 0<eh<Q('4.48e-33')
    bounds=read(cert/'claims.json')['claims']
    def limit(name):
        claim=bounds['reference.'+name]
        assert claim['relation']=='<='
        assert Q(claim['value'])==Q(claim['rational'])
        return Q(claim['value'])
    cap=limit('second-inverse')
    assert cap==Q('4.3703') and L<=limit('data-L')
    grid=[Q(int(p),int(q)) for p,q in x['breaks']]
    coeff=[[1/a] if u>=1-b else list(map(Q,c)) for u,c in zip(grid,x['h'])]
    def value(t):
        if t<b or t>1:
            return Q(0)
        i=min(len(coeff)-1,bisect.bisect_right(grid,t)-1)
        l,r=grid[i],grid[i+1]
        return poly(coeff[i],(2*t-l-r)/(r-l))
    h=value
    manifest={}
    second=read(tree/'cert_details/opnorm2.json')
    assert second['bits']==84 and second['n']==600 and second['kind']=='second'
    rows=lines('opnorm.jsonl')+[second]
    assert len(rows)==5
    for v in rows:
        n=v['n']
        transpose=v.get('transpose',1)
        key=f'{n}-{transpose}'
        assert key not in manifest
        Z,D,raw=recover(n,transpose,v)
        W=exact_matrix(n,transpose)
        result=calculate(n,transpose,W,Z,D)
        manifest[key]={'sha256':sha(raw),'exact':{k:str(t) for k,t in result.items()}}
    assert set(manifest)=={'200-0','200-1','400-0','400-1','600-1'}
    rec={k:Q(x) for k,x in manifest['600-1']['exact'].items()}
    def upper(key):
        n,e=second[key]
        assert type(n)==type(e)==int and n>0
        return Q(n)*Q(2)**e
    assert 0<rec['beta']<upper('nMi')
    assert 0<rec['k']<upper('k')
    assert 0<rec['tau']<upper('tau') and 0<rec['delta']<upper('total')
    printed=Q('4.370286649084369918')
    assert rec['K']<Q('4.370286649084363438')<upper('K')
    assert printed-ulp<upper('K')<=printed<cap
    evidence=dict(profile=shape,derivative=slope,proposals=manifest,
                  second_inverse=dict(dyadic_upper=str(upper('K')),outward=str(printed),
                                      integer_upper=str(rec['K']),margin=str(cap-rec['K'])))
    out.write_text(json.dumps(evidence,sort_keys=True,allow_nan=False,indent=1)+'\n')
    print('Five integer matrix products, 13 pieces and 12 joins verified.')


if __name__=='__main__':
    certify(*(Path(x).resolve() for x in sys.argv[1:]))
