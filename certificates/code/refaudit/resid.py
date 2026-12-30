# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
import sys,time; sys.path.insert(0,'code/refaudit')
from data import *
ctx.prec=600; t0=time.time(); D=load(); a,b,h,w,p,one=D.a,D.b,D.h,D.w,D.p,D.one
s=lambda x,n=6: arb(x).str(n)
def jumps(F): 
    m=arb(0)
    for i in range(len(F.f)-1): m=m.max(up(F.f[i+1](arb(-1))-F.f[i](arb(1))))
    return hi(m)
phi=corr(h,h,b,one); R=add(h.scale(a),phi,1); R=PW(R.P,[q-1 for q in R.f]); print('eps1=sup|a h+h*h-1| <=',s(supnorm(R)),'  eps1\' <=',s(supnorm(R.der())),"  eps1'' <=",s(supnorm(R.der().der())),' cells',len(R.f))
print('h(b)=',s(h.f[0](arb(-1))),' jumps of h <=',s(jumps(h)),' of h\' <=',s(jumps(h.der())), " of h'' (excluding 1-b):",s(max((float(up(h.der().der().f[i+1](arb(-1))-h.der().der().f[i](arb(1)))) for i in range(len(h.f)-1) if i+1!=D.top))))
W=even(w); cv=corr(W,h,b,one); R3=add(w.scale(a),cv,1); R3=PW(R3.P,[q-1 for q in R3.f]); print('eps3=sup|a w+S^T w-1| <=',s(supnorm(R3)),"  eps3' <=",s(supnorm(R3.der())),"  eps3'' <=",s(supnorm(R3.der().der())),' cells',len(R3.f)); print('jumps of w <=',s(jumps(w)))
q=add(add(corr(h,p,b,one),corr(p,h,b,one),1),add(p.scale(a),h,1),1); print('eps4=sup|a p+S p+h| <=',s(supnorm(q)))
print('F(0)-1 =',s(inner(w,h)-1),'  m~ =',s(a+h.integral(),45),'  int w - m/2 =',s(w.integral()-(a+h.integral())/2)); print('time',round(time.time()-t0,1))
