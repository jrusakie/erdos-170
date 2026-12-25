"""Independent Arb audit of the analytic lower endpoint in anonymous v2dery.
Only the printed integer data are parsed. The Sage program is not executed.
Uses python-flint 0.9.0. All successful comparisons are strict ball comparisons.
"""
from pathlib import Path
from flint import arb as R, acb as C, fmpq as Q, ctx
import flint,sys,ast,hashlib

def need(ok,msg):
    if not ok: raise ArithmeticError(msg)

def theta():
    lo,hi=(Q(i,10**12) for i in (4493409457908,4493409457910))
    def f(x): return x*x.cos()-x.sin()
    need(R.pi()<lo<hi<3*R.pi()/2,'quadrant')
    need(f(R(lo))<0<f(R(hi)),'critical point')
    return R(lo).union(R(hi))

def inputs(path):
    raw=Path(path).read_bytes()
    need(hashlib.sha256(raw).hexdigest()=='17013eaa19c4c5f8d8c7eb39569b269c9e3338c4356f0480f60f8c8e971a7b70',
         'unexpected source')
    tree=ast.parse(raw.decode().split('I = RealIntervalField')[0])
    data,leaves=[ast.literal_eval(t.value) for t in tree.body if isinstance(t,ast.Assign)]
    need(len(data)==12 and len(leaves)==15,'wrong number of disks or leaves')
    for w in leaves:
        need(w.startswith('+') and set(w)<=set('+-') and len(w)<=len(data),'invalid prefix')
        need(len(leaves[w])==2*len(w)+2 and all(type(z)==int for z in leaves[w]),'weights')
        need(not any(w.startswith(u) for u in leaves if w!=u),'overlap')
    # The prefix cylinders are disjoint, so their cardinalities suffice.
    need(sum(2**(len(data)-len(w)) for w in leaves)==2**(len(data)-1),'incomplete cover')
    return [(Q(x,10**9),Q(y,10**9),Q(r,10**7)) for x,y,r in data],leaves

def margin(t,center,delta):
    x,y,r=map(R,center)
    need(x>r>0 and y>r,'disk reaches an axis')
    w=C(x,y)
    k=-t.cos()
    D=(t/8).sin()**2
    need(0<D<(t/2).sin()**2,'far denominator')
    a,b=x+r,y+r
    near=((a/8)**2+(b/8).sinh()**2)/D
    far=(b/2).cosh()**2/D
    H=max(near.upper(),far.upper())
    gap=(w.cos()+k).abs_lower()*r-(w.sin()+k*w).abs_upper()
    gap-=b.cosh()*r*r/2+(w.abs_upper()+r)*delta*(1+H)/2
    need(gap>0,'failed Rouche inequality')
    return gap

def leaf(t,ds,word,pairs,loss):
    # Re(e^{(-b+ia)x} (p-iq)) with pointwise error. The endpoint
    # allowance at theta is constant. The remaining errors vary with x.
    u,v=pairs[:2]
    base=C(u,-v)
    init=(abs(u)+abs(v))*loss
    d2=(abs(u)+abs(v))*t*t
    rows=[]
    for j,ch in enumerate(word):
        a,b,r=map(R,ds[j])
        p,q=pairs[2*j+2:2*j+4]
        L=R(abs(p)+abs(q))
        y=b+r
        d2+=L*((a*a+b*b)*(b/2).exp()+r*(y/2).exp()*y*(2+y/2))
        rows.append((C(-b if ch=='+' else b,a),C(p,-q),r,L))
    d2=d2.upper()
    def f(x):
        x=R(x)
        val=(C(0,t*x).exp()*base).real-init
        for z,coeff,r,L in rows:
            h=r*abs(x)
            val+=((z*x).exp()*coeff).real - L*h*(z.real*x+h).exp()
        need(val>0,'nonpositive endpoint '+word)
        return val.lower()
    zero=f(0)
    stack=[(Q(-1,2),Q(0),f(Q(-1,2)),zero,0),(Q(0),Q(1,2),zero,f(Q(1,2)),0)]
    depth=cells=0
    worst=None
    while stack:
        a,b,x,y,k=stack.pop()
        slack=min(x,y)-d2*(b-a)**2/8
        if slack>0:
            cells+=1
            worst=slack.lower() if worst is None else min(worst,slack.lower())
            depth=max(depth,k)
        else:
            need(k<27,'inconclusive enclosure '+word)
            c=(a+b)/2
            z=f(c)
            stack.extend(((a,c,x,z,k+1),(c,b,z,y,k+1)))
    need(cells>0 and worst>0,'no certified cells')
    print('SEPARATOR',word,cells,depth,worst.str(10))
    return cells,worst

def certify(path):
    ctx.prec=192
    ctx.threads=1
    print('Arb',flint.__version__,flint.__FLINT_VERSION__,ctx.prec,ctx.threads)
    ds,leaves=inputs(path)
    t=theta()
    K=2-2*t.cos()
    print('theta',t.str(14),'K',K.str(13))
    big=(Q(217,20),Q(3,2),Q(2,5))
    g=margin(t,big,Q(1,100))
    need(K+Q(1,100)>Q(2437,1000),'symmetry threshold')
    print('SYMMETRY margin',g.str(10))
    delta=Q(24,10000)
    g=margin(t,big,delta)
    rad=C(*big[:2]).abs_upper()+big[2]
    sep=(8*g/(rad*(K+delta))).sqrt()/rad/R((big[1]+big[2])/2).exp()
    need(sep>Q(1,100) and K+delta>Q(243678,100000),'reflection')
    print('REFLECTION',sep.str(10))
    delta=Q(1,20000)
    for i,d in enumerate(ds): print('DISK',i+1,margin(t,d,delta).str(10))
    bounds=[leaf(t,ds,w,p,(delta/K).sqrt()) for w,p in leaves.items()]
    need((K+delta)>Q(24345172564,10**10),'squared lower threshold')
    need((K+delta).sqrt()>Q(15602939647,10**10),'lower threshold')
    print('PREFIX COVER',len(leaves),2**(len(ds)-1),'CELLS',sum(n for n,v in bounds))
    print('LOWER PASS', (K+delta).sqrt().str(13))
if __name__=='__main__': certify(sys.argv[1])
