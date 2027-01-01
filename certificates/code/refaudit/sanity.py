# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: numerical attempts to VIOLATE the certified statements (double precision; a violation would mean an error in certify.py / the lemmas)."""
import sys,time; sys.path.insert(0,'code/refaudit')
from certify import *
import dbl_strict as dbl, numpy as np, facts as R
import binary64 as det
if __name__=='__main__':
    ctx.prec=400; D=load(); bt=R.b; at=R.a; rg=np.random.default_rng(7); x=np.linspace(bt-2e-4,1,40001)
    for d0 in (1e-6,2e-5,1e-4):
        C=certify(D,d0,verbose=False); f=lambda k:float(C[k]); S=[]
        for t in (-1,-.7,-.3,-.05,.05,.3,.7,1): s=dbl.solve(bt+t*d0,14); S.append(s)
        ea=max(abs(s.a-at) for s in S)/f('raB'); eh=max(abs(dbl.ev(s,s.h,x)-R.h(x)).max() for s in S)/f('rH'); y=x[x>bt+d0]; ew=max(abs(dbl.ev(s,s.w,y)-R.w(y)).max() for s in S)/f('rW')
        g=max(abs(s.b-r.b)/abs(s.a-r.a) for s in S for r in S if s is not r)/f('Gam'); q=[]; 
        for s in S:
            for r in S:
                if s is r: continue
                al=r.a-s.a; q.append((r.m-s.m-(1-s.F0)*al)/al**2)
        print('d0=%g  true/certified:  |a_b-a| %.3f  |h_b-h| %.3f  |w_b-w| %.3f  Gamma %.3f ;  convexity quotient in [%.4f,%.4f], certified c=%.4f'%(d0,ea,eh,ew,g,min(q),max(q),f('c'))); assert max(ea,eh,ew,g)<=1 and (min(q)>=f('c') or d0<1e-5)
    # wide test of the convexity inequality along the branch (window certificates glued in cover.py: c>=0.5454)
    bs=np.linspace(.0885,.1925,27); S=[dbl.solve(float(b),14) for b in bs]; q=[(r.m-s.m-(1-s.F0)*(r.a-s.a))/(r.a-s.a)**2 for s in S for r in S if r is not s]; print('branch b in [.0885,.1925]: a in [%.5f,%.5f], convexity quotient min %.4f max %.4f (certified >= 0.5454)'%(min(s.a for s in S),max(s.a for s in S),min(q),max(q))); assert min(q)>.5454
    print('   a(b) decreasing:',all(u.a>v.a for u,v in zip(S[:-1],S[1:])),' min m on the grid',min(s.m for s in S),'>= m*',R.m)
    # sign theorem for v^ : theta(xi_k)=k pi, theta=b xi+arctan(B/A)
    xi=np.arange(.5,3000,.01); y=R.vhat(xi); k=np.nonzero(y[1:]*y[:-1]<0)[0]; z=xi[k]+.01*y[k]/(y[k]-y[k+1]); f0,f1,f2=1-R.F(bt,side=-1),-R.F(bt-1e-15,1),-R.F(bt-1e-15,2); th=bt*z+det.atan((f1/z)/(f0-f2/z**2)); n=np.arange(1,len(z)+1); print('zeros of v^ in (0.5,3000): %d ; max |theta(xi_k)-k pi| for k>=2: %.4f (proved <=.0143) ; k=1: %.4f'%(len(z),abs(th-n*np.pi)[1:].max(),abs(th-n*np.pi)[0])); assert abs(th-n*np.pi)[1:].max()<=.0143
    E=xi**2*(y-2*R.m*R.wb*det.sin(bt*xi)/xi); print('max xi^2|v^-2 m w(b) sin(b xi)/xi| on [20,3000]: %.4f (certified 7.09) ; min v^ = %.12f at %.3f'%(abs(E[xi>=20]).max(),y.min(),xi[y.argmin()]))
    t=np.linspace(0,60,600001); l=.039876237234061982; print('sup |v| e^{lam x} on [0,60]: %.6f (certified 1.0607) ; min W on [b,60]: %.4e ; max v %.8f min v %.8f'%((abs(R.v(t))*det.exp(l*t)).max(),R.W(t[t>=bt]).min(),R.v(t).max(),R.v(t).min()))
    t=np.linspace(-15,0,300001); u=R.F(t); s=(t>-bt)&(t<-1e-4); print('F on x<0: range on [-15,-b]: [%.6f,%.6f] ; (1-F)/x^2 on (-b,0): [%.5f,%.5f]'%(u[t<-bt].min(),u[t<-bt].max(),((1-u[s])/t[s]**2).min(),((1-u[s])/t[s]**2).max())); t=np.linspace(1e-3,bt-1e-9,200001); q=(1-R.F(t))/t**2; print('(1-F)/x^2 on (0,b): [%.8f,%.6f]'%(q.min(),q.max()))
    t=np.linspace(1e-6,bt-1e-6,200001); q=R.sigma(t)/(bt-t); print('sigma/(b-t) on (0,b): [%.8f,%.8f]'%(q.min(),q.max())); t=np.linspace(bt,1-bt-1e-6,400001); print('min w/(1/a-h) on [b,1-b): %.10f'%(R.w(t)/(1/R.a-R.h(t))).min())
