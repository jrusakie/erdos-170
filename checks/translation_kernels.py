#!/usr/bin/env python3
"""Profile bounds for the auxiliary translation proof."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import legendre as leg
from flint import arb as A, ctx
from legendre import q, X, intg, absolute, normalized, NAMES, PAPER

def need(ok,name):
    if not ok:
        raise ArithmeticError(name)


def value(x):
    return A(q(x))


def norm(p):
    return A(intg(p*p,-1,1)).sqrt()


def profiles():
    c=leg.coefficients((PAPER/'E-kernels.tex').read_text())
    text=(PAPER/'06-kernels.tex').read_text()
    s=value('.055')
    b=A(q('.16019716051723549'),q('1e-16'))
    C=value('.05')
    U=value('.006212')
    a0=value('.19856')
    i=s.sqrt()
    lam=lambda z:i*(2*(z-b)).exp()
    hi=value('1.60783')
    j0=U*value('5.282905')
    j1=value('1.943628')+U*value('17.715991')
    j2=U*value('1.365228')
    j3=value('.412422')+U*value('13.699915')
    j4=value('3.062510')+U*value('18.974682')
    j5=U*value('13.455223')
    N=value('15.2291')+U*value('170.0395')+value('3.3682')+U*value('35.2591')
    slopes=(j1/i+j2/lam(2*b)+j3/lam(1-b)+j4*i+j5*lam(1-b))
    mb=a0/lam(b-s)+j0*lam(b+s+C)
    mt=hi*lam(1+s)
    jumps=(mb**2+mt**2).sqrt()
    tilts=j1/lam(b-s)+j2/lam(2*b-s-C)+j3/lam(1-b-s-C)+j4*lam(b+s+C)+j5*lam(1-b+s+C)
    need(leg.TH==q('.95') and b>value('.16019') and b<value('.16020'),'constants')
    bounds=(('.009996','.018232'),('.007662','.015846'),('.005238','.013740'),
            ('.001941','.009158'),('.000917','.006583'))
    s2=value('.000174')
    s2small=leg.VS*q('11.6')/leg.TH
    need(s2small<q('2.74e-7') and s2small<q('.46')*q('.01')**2 and
         s2small<q('.001')*q('.06')**2,'small kernel')
    for k,n in enumerate(NAMES):
        r=leg.number_row(text,'Legendre '+n)
        D=leg.D[k]
        _,p=normalized(c[n])
        v=s*s*leg.TH/D**2
        # Multiplying the adverse powers of delta by the power of the
        # variance first makes all exponents of delta positive.
        ej=p.integral()
        ej=ej(1)-ej
        er=ej.integral()
        er=er(1)-er
        step=A(2*intg(ej**2,0,1)*s).sqrt()
        ramp=A(2*intg(er**2,0,1)*s**3).sqrt()
        mass=absolute(p)
        square=absolute(X**2*p)
        d1=(2*s).exp()*2*(i*j0*step+slopes*ramp+N*s**2*square/2)
        d2=v*((2*(C+s)).exp()*mass*N+norm(p)*tilts/s.sqrt()+
                    norm(p.derivative())*jumps/(s*s.sqrt()))
        d2+=(2*v).sqrt().sqrt()**3*value('2/3').sqrt()*abs(p(1))*jumps/s
        K=leg.convolutions(p)[0]
        central=2*intg(K,0,q('.01')/q('.055'))
        exceed=intg(K,q('.06')/q('.055'),2)
        need(d1<value(bounds[k][0]) and d2<value(bounds[k][1]),n+' rounded components')
        need(mass<q('1.08') and d1+d2<value('.0283') and
             v>=r[1] and r[1]*r[3]/leg.TH<s2 and
             2*intg(K*X**2,0,2)*D**2<=r[3],n+' smoothing and variance')
        need(central>q('.54') and exceed<q('.0005') and
             intg(K,0,2)==q('.5'),n+' central mass and tail')
        print(n,'delta max',s.str(5),'weighted losses',d1.str(9),d2.str(9),
              (d1+d2).str(10),'central',A(central).str(8),'tail',A(exceed).str(8),flush=True)
    print('TRANSLATED KERNELS PASS 5 Legendre profiles and H0-H3')


if __name__=='__main__':
    ctx.prec=300
    profiles()
