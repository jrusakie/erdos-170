# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""loads data/refaudit/approx.json as exact ball objects"""
import sys; sys.path.insert(0,'code/refaudit')
from core import *
OUT='data/refaudit/'
class Data: pass
def load(fn=OUT+'approx.json'):
    C=json.load(open(fn)); D=Data(); D.b=frac(C['b']); D.aq=frac(C['a']); D.a=arb(D.aq); D.P=[fmpq(int(p),int(q)) for p,q in C['breaks']]; D.n=C['n']
    b=D.b; assert D.P[0]==b and D.P[-1]==1 and (1-b) in D.P and all(u<v for u,v in zip(D.P[:-1],D.P[1:]))
    pol=lambda c:arb_poly([arb(frac(x)) for x in c])
    D.h=PW(D.P,[pol(c) for c in C['h']]); D.w=PW(D.P,[pol(c) for c in C['w']]); D.p=PW(D.P,[pol(c) for c in C['p']]); D.one=fmpq(1)
    # on [1-b,1] replace h~ by the constant 1/a~ (exact consequence of the equation: h*h=0 there)
    k=D.P.index(1-b); D.top=k; D.h=PW(D.P,D.h.f[:k]+[arb_poly([1/D.a])]*(len(D.P)-1-k)); D.p=PW(D.P,D.p.f[:k]+[arb_poly([-1/D.a**2])]*(len(D.P)-1-k))
    return D
