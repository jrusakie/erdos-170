"""Rebuild both proposed inputs using the original profile only as a source
for the two scalar anchors, grid and target integral. No output of the solver,
residual report or expected digest is used to calculate the witnesses.
Run inside a fresh scratch tree with code/ and a single anchor JSON.
"""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,'code/refaudit')
from hpsolve import ctx,arb,dec,frac,solve
from anchored import construct
ctx.prec=720
source=json.loads(Path('data/repro170/anchors.json').read_bytes())
n,extra=28,((-1,8),(2,-8))
b=frac(source['b'])
s,a,h,w,p,g,_=solve(b,n,extra,90,verbose=True,want_p=True)
def rounded(x):
    st=dec(x,70)
    if not abs((x-arb(frac(st)))*arb(10)**70)<arb('0.4999999999'):
        raise ArithmeticError('unstable rounding')
    return st
def coeff(F):return [[rounded(c) for c in (q.coeffs()+[arb(0)]*n)[:n]] for q in F.f]
assert [[str(q.p),str(q.q)] for q in s.P]==source['breaks']
d=dict(source,a=rounded(a),h=coeff(h),w=coeff(w),p=coeff(p))
out=construct(source,d)
doc=Path('data/refaudit/approx.json')
with doc.open('x') as f:json.dump(out,f,indent=0)

