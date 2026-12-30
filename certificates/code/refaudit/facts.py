# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""facts.py  (tag refaudit) -- fast vectorised double functions for the ONE reference (a*,b*,h*,w*,m*) of Erdos #170.   Needs only numpy.

    import sys; sys.path.insert(0,'code/refaudit'); import facts as R
    R.a, R.b, R.m, R.wb (=w(b+)), R.hpb (=h'(b+)), R.beta (=a h'(b+)), R.j (=a w(b)), R.c0        constants (double)
    R.h(x,der), R.w(x,der), R.p(x,der)      on [b,1], 0 outside                    (der=0,1,2,3 : derivative inside the smooth pieces)
    R.W(x,der)                              all real x: even, 0 on (-b,b), =w on [b,1], renewal extension beyond 1
    R.v(x,der)=1-m W,   R.F(x,der)=(W*mu*)(x) all real x (=1 on [b,inf)),   R.phi(t,der)=int h(x)h(x+t)dx (even, 0 for |t|>=1)
    R.sigma(t)=phi(t)-1 on 0<|t|<b, 0 else ;   R.rho(t)=a h(|t|)+phi(t) (=1 on [b,1])
    R.vhat(xi)=int_R v(x)cos(xi x)dx ;   R.muhat2(xi)=|a+int h e^{-i xi u}du|^2
    R.BREAKS[name] = list of (location, order k, jump of the k-th derivative in the direction of increasing x) of the low order TRUE break points
    R.CERT[name] = (lo,hi) certified enclosure of a constant of the table ; R.names() lists them ; R.pieces(name) = piece boundaries used here
Convention at a break point: value from the right in |x| (side=+1); side=-1 gives the limit from the left in |x|;  h(1),w(1),phi(1) are the limits at 1-.
ACCURACY (code/refaudit/test_facts.py, against 100-digit ball arithmetic): |error|<=2e-15 for h,w,W,F,phi, 3e-15 for v ; der=1: 2e-14 ; der=2: 5e-12 ;
der=3: 6e-9 ; vhat: 1e-12 near the peak xi=4.4953 (value 26.57), 1e-15 elsewhere up to xi=1000.   NOT for proofs: the proofs use the arb data (approx.json, table.json, modes.json)."""
import json,os
import numpy as np
from numpy.polynomial import chebyshev as _C
_dir=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../data/refaudit'))
_J=json.load(open(os.path.join(_dir,'ref.json')))
a,b,m=(float(_J['constants'][k]) for k in ('a','b','m')); X=_J['constants']['X']
CERT={k:(tuple(float(t) for t in v) if isinstance(v,list) else (float(v),)*2) for k,v in _J['table'].items()}
def names(): return sorted(CERT)
wb,hpb,beta,j,c0=(sum(CERT[k])/2 for k in ('w(b+)',"h'(b+)","beta=a h'(b+)",'j=a w(b+)',"c0=int_b^1 w phi''"))
class _PP:
    def __init__(s,d):
        s.P=np.array([float(t) for t in d['breaks']]); s.c=(s.P[1:]+s.P[:-1])/2; s.r=(s.P[1:]-s.P[:-1])/2; n=max(len(t) for t in d['cheb']); C=np.zeros((n,len(s.c)))
        for i,t in enumerate(d['cheb']): C[:len(t),i]=[float(u) for u in t]
        s.C=[C]
        for k in range(3): s.C.append(_C.chebder(s.C[-1],axis=0)/s.r)
    def __call__(s,x,der=0,side=1):
        i=np.clip(np.searchsorted(s.P,x,side='right' if side>0 else 'left')-1,0,len(s.c)-1); return _C.chebval((x-s.c[i])/s.r[i],s.C[der][:,i],tensor=False)
_f={k:_PP(d) for k,d in _J['fun'].items()}
def pieces(name): return _f[name].P.copy()
_md=np.array([[float(t) for t in r] for r in _J['modes']]); _s=_md[:,0]+1j*_md[:,1]; _cv=_md[:,2]+1j*_md[:,3]; _cg=_md[:,4]+1j*_md[:,5]
def _modes(x,c,der):
    return 2*np.real(np.exp(np.multiply.outer(x,_s))@(c*_s**der))
def _wrap(fun):
    def g(x,der=0,side=1):
        x=np.asarray(x,float); y=fun(np.atleast_1d(x),der,side); return y.reshape(x.shape) if x.ndim else float(y[0])
    g.__name__=fun.__name__; return g
def _seg(f,x,der,side): return np.where((x>=b)&(x<=1),f(np.clip(x,b,1.),der,side),0.) if side>0 else np.where((x>b)&(x<=1),f(np.clip(x,b,1.),der,side),0.)
@_wrap
def h(x,der=0,side=1): return _seg(_f['h'],x,der,side)
@_wrap
def w(x,der=0,side=1): return _seg(_f['w'],x,der,side)
@_wrap
def p(x,der=0,side=1): return _seg(_f['p'],x,der,side)
def _v(y,der,side):                                     # y=|x|
    ins=(y>=b) if side>0 else (y>b); out=np.where(ins,(1. if der==0 else 0.)-m*_f['W'](np.clip(y,b,X),der,side),1. if der==0 else 0.); q=y>X
    if q.any(): out[q]=_modes(y[q],_cv,der)
    return out
def _odd(x,out,der): return np.where(x<0,-out,out) if der%2 else out
@_wrap
def v(x,der=0,side=1): return _odd(x,_v(abs(x),der,side),der)
@_wrap
def W(x,der=0,side=1):
    y=abs(x); ins=((y>=b) if side>0 else (y>b))&(y<=X); out=np.where(ins,_f['W'](np.clip(y,b,X),der,side),0.); q=y>X
    if q.any(): out[q]=((1. if der==0 else 0.)-_modes(y[q],_cv,der))/m
    return _odd(x,out,der)
@_wrap
def F(x,der=0,side=1):
    one=1. if der==0 else 0.; out=np.full(x.shape,one); q=((x<b) if side>0 else (x<=b))&(x>=0)
    if q.any(): out[q]=_f['Fpos'](x[q],der,1)
    q=(x<0)&(x>=1.-X)
    if q.any(): out[q]=(-1)**der*_f['Fneg'](-x[q],der,side)
    q=x<1.-X
    if q.any(): out[q]=one-(-1)**der*_modes(-x[q],_cg,der)
    return out
@_wrap
def phi(t,der=0,side=1): y=abs(t); return _odd(t,np.where(y<=1,_f['phi'](np.clip(y,0,1.),der,side),0.),der)
def sigma(t): t=np.asarray(t,float); return np.where((abs(t)<b)&(t!=0),phi(t)-1,0.)
def rho(t): return a*h(np.abs(t))+phi(t)
def _quad(P,n):
    z,g=np.polynomial.legendre.leggauss(n); c=(P[1:]+P[:-1])/2; r=(P[1:]-P[:-1])/2; return (c[:,None]+r[:,None]*z).ravel(),(r[:,None]*g).ravel()
def muhat2(xi): return _mv(xi)[0]
def _mv(xi):
    xi=np.atleast_1d(np.asarray(xi,float)); mu2=np.empty(xi.shape); G=np.empty(xi.shape); k=np.argsort(abs(xi)); 
    for q in np.array_split(k,max(1,len(k)//4096+1)):
        if not len(q): continue
        t=xi[q]; n=int(abs(t).max()*b/2)+26; x,g=_quad(np.array([0,b]),n); f=_f['Fpos'](x); sg=_f['phi'](x)-1; c=np.cos(np.multiply.outer(t,x)); G[q]=c@(g*(1-f)); s=a*a+2*np.sinc(t/np.pi)+2*(c@(g*sg))
        u=s<.02
        if u.any():                                     # near a minimum of |mu^| use the amplitude itself (no cancellation)
            x,g=_quad(_f['h'].P,int(abs(t[u]).max()/8)+26); z=np.exp(-1j*np.multiply.outer(t[u],x))@(g*_f['h'](x)); s[u]=abs(a+z)**2
        mu2[q]=s
    return mu2,G
def vhat(xi):
    """v^(xi) = 2 a m int_0^b (1-F)cos(xi x)dx / |mu^(xi)|^2"""
    x=np.asarray(xi,float); mu2,G=_mv(x); y=2*a*m*G/mu2; return y.reshape(x.shape) if x.ndim else float(y[0])
def _mid(k): return sum(CERT[k])/2
_h1,_w1=hpb,_mid("w'(b+)")
BREAKS=dict(
  h=[(b,1,hpb),(1-b,2,hpb/a**2),(1.,0,-1/a)],            # h continuous at b ; h=1/a on [1-b,1]
  w=[(b,0,wb),(1-b,1,-wb/a**2),(2*b,2,-wb*hpb/a),(1-b,2,_w1/a**2)],
  W=[(b,0,wb),(1-b,1,-wb/a**2),(1+b,1,wb/a**2),(2*b,2,-wb*hpb/a),(1-b,2,_w1/a**2),(1+b,2,_w1/a**2),(2-b,2,-wb/a**4),(2+b,2,wb/a**4)],   # up to order 2 on [b,3)
  phi=[(0.,1,-1/a**2),(b,3,hpb/a**3),(1-b,2,-hpb/a)],    # as an even function on R: phi' jumps at 0 by -1/a^2 ; phi=0 on [1-b,1]
  F=[(-b,0,-a*wb),(0.,2,-wb*hpb),(b,0,a*wb)])            # F(-b-)=1.00348, F(-b+)=.90202 ; C^1 at 0 with F'(0)=0 ; F(b-)=.89854, F=1 on [b,inf)
if __name__=='__main__':
    import time; x=np.random.default_rng(0).uniform(0,1,10**6)
    for f in (h,w,W,F,phi,v): t=time.time(); f(x); print(f.__name__,'%.3f s per 10^6 points'%(time.time()-t))
    t=time.time(); vhat(300*x[:10**5]); print('vhat %.3f s per 10^5 points'%(time.time()-t)); print('a,b,m',a,b,m,' w(b),h\'(b),beta,j,c0',wb,hpb,beta,j,c0)
