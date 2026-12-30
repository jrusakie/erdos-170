# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit: negative controls.  The certificate must notice corrupted input: the certified radius has to cover the injected error, or certify must stop."""
import sys; sys.path.insert(0,'code/refaudit')
from certify import *
def run(name,change,d0=1e-6):
    D=load(); change(D)
    try: R=certify(D,d0,verbose=False); return name,R
    except (AssertionError,ArithmeticError) as e: return name,repr(e)[:60]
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
        import hpsolve; s_,A,h,w,p,G,st=hpsolve.solve(D.b+fmpq(1,10**5),20,(),30,verbose=False); D.b=D.b+fmpq(1,10**5); D.P=s_.P; D.top=s_.top; D.aq=frac(dec(A,40)); D.a=arb(D.aq); m_=len(s_.P)-1-s_.top; D.h=PW(s_.P,h.f[:s_.top]+[arb_poly([1/D.a])]*m_); D.w=w; D.p=PW(s_.P,p.f[:s_.top]+[arb_poly([-1/D.a**2])]*m_)
    for name,ch_,key,inj in (('a~ + 1e-12',ca,'Aerr',1e-12),('h~ + 1e-10 on one piece',ch,'Herr',1e-10),('w~ + 1e-10 on one piece',cw,'Werr',1e-10),('p~ + 1e-3 on one piece',cp,None,0),('p~ -> -p~',cs,None,0),('b~ + 1e-5 (exact solution there)',cb,'Berr',1e-5)):
        n,R=run(name,ch_)
        if isinstance(R,str): print('%-34s: REJECTED %s'%(n,R)); continue
        print('%-34s: Aerr %.1e Berr %.1e Herr %.1e Werr %.1e Merr %.1e c %.4f'%((n,)+tuple(f(R,k) for k in ('Aerr','Berr','Herr','Werr','Merr','c'))))
        if key: assert f(R,key)>=inj*.999,'certified radius does not cover the injected error'
        if name.startswith('p~ + '): assert f(R,'c')<f(R0,'c')
    print('negative controls OK')
