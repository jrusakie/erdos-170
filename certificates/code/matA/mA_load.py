# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_load.py -- float64 assembly of the Galerkin matrices from data/matA/gal_N.json, with entrywise error bounds.
Each returned pair (M, E): M float64 matrix, E entrywise bound of |M - exact Galerkin matrix| (exact = of the explicit kernel built from the
refaudit approximants and Y~).  Rounding: every entry is a product of <= 4 doubles (relative error <= 4u each) -> 8u|M| + propagated radii."""
import json, numpy as np
from fractions import Fraction
OUT='data/matA/'
U=2.0**-53
def load(N):
    G=json.load(open(OUT+'gal_%d.json'%N)); n=G['n']; t=float(Fraction(*G['t']))
    A={k:np.array(G[k]) for k in ('tau_v','tau_Y','tau_B','tau_K','eta_h','eta_p','Ex','ch')}
    i,j=np.indices((n,n)); d=np.abs(i-j); s=i+j
    def mk(mid,rad): return mid, rad+2*U*np.abs(mid)          # value interval incl. conversion of the mid to double
    tv,rv=mk(*A['tau_v'].T); ty,ry=mk(*A['tau_Y'].T); tb,rb=mk(*A['tau_B'].T); tk,rk=mk(*A['tau_K'].T); eh,rh=mk(*A['eta_h'].T); ep,rp=mk(*A['eta_p'].T); ex,rx=mk(*A['Ex'].T); ch,rc=mk(*A['ch'].T)
    tinv=1/t; et=4*U  # 1/t rounding
    EE=np.outer(ex,ex); rEE=np.outer(rx,np.abs(ex))+np.outer(np.abs(ex),rx)+np.outer(rx,rx)
    out={}
    def prod(a,ra,b_,rb_,scale):     # scale*a*b with bounds
        M=scale*a*b_; E=scale*(np.abs(a)*rb_+ra*np.abs(b_)+ra*rb_)+10*U*np.abs(M); return M,E
    out['V']=prod(EE,rEE,tv[d],rv[d],tinv); out['Y']=prod(EE,rEE,ty[d],ry[d],tinv)
    out['B']=(tb[d]*tinv, rb[d]*tinv+6*U*np.abs(tb[d]*tinv)); out['Ks']=(tk[d], rk[d])
    out['H']=prod(ch[d],rc[d],eh[s],rh[s],tinv); out['P']=prod(ch[d],rc[d],ep[s],rp[s],tinv)
    out['n']=n; out['t']=t; out['tq']=Fraction(*G['t']); out['E0']=G['E0']; out['En']=G['En']; out['J']=G['J']; out['ke']=G['ke']
    return out
