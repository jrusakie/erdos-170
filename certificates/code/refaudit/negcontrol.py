# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: negative controls.  The certificate must notice corrupted input: the certified radius has to cover the injected error, or certify must stop."""
import sys; sys.path.insert(0,'code/refaudit')
from certify import *
from opnorm import trace,endpoint
from pathlib import Path
import hashlib
if not __debug__:raise RuntimeError('Assertions required')
def run(name,change,d0=1e-6):
    D=load(); change(D)
    try:
        R=certify(D,d0,verbose=False)
    except AssertionError as e:
        if change not in (cs,cb): raise
        tb=e.__traceback__
        while tb.tb_next is not None: tb=tb.tb_next
        frame=tb.tb_frame
        path=Path(frame.f_code.co_filename)
        assert path.resolve()==Path('code/refaudit/certify.py').resolve()
        assert hashlib.sha256(path.read_bytes()).hexdigest()=='eae051b25acccb713ecbc47a696ac37e91ee20c698e2b4365c2f4926eff7c7a6'
        pos=frame.f_code.co_name,tb.tb_lineno
        a=frame.f_locals
        if change is cs:
            assert pos==('ball',39) and bool(a['pbl']<0)
            K,qn,pbl,ra,rh,PP=(a[q] for q in ('K','qn','pbl','ra','rh','PP'))
            err1=2*K*qn/pbl-ra;err2=2*K*qn*(1+PP/pbl)-rh
            # Both required inequalities are strict. Zero equals zero, so both fail.
            assert all(v.is_zero() for v in (ra,rh,qn,err1,err2))
            trace(dict(case='reversed-p',location=pos,pbl=endpoint(pbl),excess_lo=[endpoint(err1,False),endpoint(err2,False)]))
        else:
            assert pos==('certify',61) and bool(a['c']>0)
            da=a['R']['da']; dA=a['dA']
            assert bool(dA>da) and bool(da>0)
            # Even the lower bound on the mismatch exceeds the admissible value.
            gap=abs(1-a['F0'])-(a['rW0']*(a['H1']+a['rh0'])+a['W1']*a['rh0'])
            assert bool(gap>2*a['c']*da)
            trace(dict(case='shifted-b',location=pos,dA=endpoint(dA,False),da=endpoint(da),
                       gap_lo=endpoint(gap,False),limit_hi=endpoint(2*a['c']*da)))
        return name,repr(e)[:60]
    if change in (cb,cs):raise AssertionError('missing rejection')
    return name,R
def round_trial(t,places):
    scale=10**places
    v=frac(dec(t,places))
    assert bool(abs(t-arb(v))*scale<arb('0.5'))
    return v
def bump(F,i,eps): F.f[i]=F.f[i]+arb_poly([eps]); return F
if __name__=='__main__':
    ctx.prec=400; D0=load(); R0=certify(D0,1e-6,verbose=False); f=lambda R,k:float(R[k]); print('clean          : Aerr %.1e Herr %.1e Werr %.1e Merr %.1e c %.4f'%tuple(f(R0,k) for k in ('Aerr','Herr','Werr','Merr','c')))
    def top(D): D.h=PW(D.P,D.h.f[:D.top]+[arb_poly([1/D.a])]*(len(D.P)-1-D.top))
    def ca(D): D.a=D.a+arb(10)**-12; top(D)
    def ch(D): bump(D.h,4,arb(10)**-10)
    def cw(D): bump(D.w,4,arb(10)**-10)
    def cp(D): bump(D.p,4,arb(10)**-3)
    def cs(D): D.p=D.p.scale(-1)
    def cb(D):                                              # solution of another b: residuals fine, but F(0)<>1
        import hpsolve
        old=D.b; D.b=old+fmpq(1,10**5)
        s_,A,h,w,p,G,st=hpsolve.solve(D.b,20,(),76,verbose=False)
        D.P=s_.P; D.top=s_.top; D.aq=round_trial(A,40); D.a=arb(D.aq)
        m_=len(s_.P)-1-s_.top
        # The trial polynomials are only inputs for a deliberate perturbation.
        # All residuals, inverses, and rejections are recomputed by certify().
        def trial(rows):
            return [[round_trial(t,54) for t in poly.coeffs()] for poly in rows]
        hh,ww,pp=trial(h.f[:s_.top]),trial(w.f),trial(p.f[:s_.top])
        def pol(rows):return [arb_poly([arb(q) for q in row]) for row in rows]
        D.h=PW(s_.P,pol(hh)+[arb_poly([1/D.a])]*m_); D.w=PW(s_.P,pol(ww))
        D.p=PW(s_.P,pol(pp)+[arb_poly([-1/D.a**2])]*m_)
        assert D.b-old==fmpq(1,10**5) and D.P[0]==D.b
        trace(dict(case='trial',delta=str(D.b-old),b=str(D.b),a=str(D.aq),partition=list(map(str,D.P)),top=D.top,
                   hwp=[[[str(q) for q in row] for row in rows] for rows in (hh,ww,pp)]))
    for name,ch_,key,inj in (('a~ + 1e-12',ca,'Aerr',1e-12),('h~ + 1e-10 on one piece',ch,'Herr',1e-10),('w~ + 1e-10 on one piece',cw,'Werr',1e-10),('p~ + 1e-3 on one piece',cp,None,0),('p~ -> -p~',cs,None,0),('b~ + 1e-5 (trial at shifted b)',cb,'Berr',1e-5)):
        n,R=run(name,ch_)
        if isinstance(R,str): print('%-34s: REJECTED %s'%(n,R)); continue
        print('%-34s: Aerr %.1e Berr %.1e Herr %.1e Werr %.1e Merr %.1e c %.4f'%((n,)+tuple(f(R,k) for k in ('Aerr','Berr','Herr','Werr','Merr','c'))))
        if key:
            assert f(R,key)>=inj*.999,'certified radius does not cover the injected error'
            assert bool(R[key]>=arb(str(inj)))
            trace(dict(case=key,radius_lo=endpoint(R[key],False),inject=str(inj)))
        if name.startswith('p~ + '):
            assert f(R,'c')<f(R0,'c') and bool(R['c']<R0['c'])
            trace(dict(case='bumped-p',c_upper=endpoint(R['c']),orig_lower=endpoint(R0['c'],False)))
    print('negative controls OK')
