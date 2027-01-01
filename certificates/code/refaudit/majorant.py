"""Independent, directed integration on a vertical line for the modal cross-check.
The approximation and transfer assumptions of refaudit still apply. The compact
integral is bounded by an affine Taylor polynomial with a proven uniform remainder.
Every accepted contribution has a uniquely determined outward dyadic numerator.
"""
from flint import arb, acb, arb_poly,ctx
import math
if not __debug__:raise RuntimeError('Assertions required')
SCALE=1<<112
def exactcell(x):
    # Refuse even a disputed last digit of the *majorant*. No rounding of an
    # already-computed output or midpoints of intervals containing unknowns.
    a=arb(x)*SCALE
    k=a.ceil().unique_fmpz()
    if k is None or not bool(a>k-1) or not bool(a<=k):
        raise ArithmeticError('insufficient precision for upper bound: '+str(x))
    return int(k)
def upper(x):return arb(exactcell(x))/SCALE
def polycap(q,i,n):
    # Sum of coefficient moduli on the scaled cell [-1,1].
    h=arb(1)/n; c=-1+(2*i+1)*h
    return sum((abs(a) for a in q(arb_poly([c,h])).coeffs()),arb(0))
def moment(p,sigma,k,square=False,n=16):
    tot=arb(0)
    for q,c,r in zip(p.f,p.c,p.r):
        for i in range(n):
            x=arb(c)+arb(r)*(-1+arb(2)*(i+1)/n)
            t=polycap(q,i,n)*(sigma*x).exp()
            tot+=arb(2)*arb(r)/n*(t*t if square else t)*x**k
    return upper(tot*(1+arb(2)**-22))
def variation(F,sg):
    total=arb(0)
    for q,c,r in zip(F.N.f,F.N.c,F.N.r):
        g=q.derivative()*arb(1/r)+q*sg
        for i in range(8):
            b=arb(c)+arb(r)*(-1+arb(i+1)/4)
            total+=polycap(g,i,8)*(sg*b).exp()*arb(r)/4
    jumps=F.a+F.a*F.m*F.wb*(sg*F.b).exp()
    # Also include jumps of the reduced polynomial model and both outer edges.
    jp=arb(0)
    for j,x in enumerate(F.N.P):
        before=F.N.f[j-1](arb(1)) if j else arb(0)
        after=F.N.f[j](arb(-1)) if j<len(F.N.f) else arb(0)
        jp+=abs(after-before)*(sg*arb(x)).exp()
    return upper((total+jumps.max(jp))*(1+arb(2)**-22))
def outward_float(x):
    # Keep both the binary number and its JSON decimal on the safe side.
    val=math.nextafter(float(x.upper()),math.inf)
    assert math.isfinite(val) and bool(arb(val)>x) and bool(arb(str(val))>x)
    return val
def proof(F,sg,S,B,C,legacy_tv,legacy_m2,legacy_C,Y=700):
    assert ctx.prec>=600 and len(S)==len(B)==len(C)
    # Match the existing complex transfer enclosure component by component.
    EPS=arb('3e-27')
    from fourier import CB
    assert bool(abs(CB)<EPS)
    low_a=F.a-EPS
    assert bool(low_a>0)
    bound3N=moment(F.N,sg,3); bound3H=moment(F.H,sg,3)
    H2=moment(F.H,sg,0,True); tvn=variation(F,sg)
    assert bool(H2>=legacy_m2) and bool(tvn>=legacy_tv)
    pole_error=arb('1e-16')
    poles=[]
    for z,bx,c in zip(S,B,C):
        # Krawczyk has certified the root. Bound the exact residue over the
        # whole root box as well, not just at the Newton centre.
        assert bool(abs(bx-z)<arb('2e-20')) and bool(bx.real>-sg) and bool(bx.imag>0)
        Nv,_,_,Mp=F.box(z,3e-20)
        assert bool(abs(Mp)>0)
        cc=acb(c.real.mid(),c.imag.mid())
        assert bool(abs(bx-z)<pole_error) and bool(abs(Nv/Mp-cc)<pole_error)
        poles.extend([(z,cc),(z.conjugate(),cc.conjugate())])
    # Tail by the same variation inequality, using adverse endpoints.
    tvh=2*sg.exp()/low_a
    assert bool(low_a>tvh/Y)
    Ct=tvn/(low_a-tvh/Y)
    for z,c in poles:
        den=1-(abs(z.imag)+pole_error)/Y
        assert bool(den>0)
        Ct+=(abs(c)+pole_error)/den
    tail=upper(Ct**2/Y)
    # A branch is always a subinterval of [k,k+1] with exact dyadic endpoints.
    total=0; leaves=[]; attempts=0
    stack=[(k,0) for k in range(Y-1,-1,-1)]
    while stack:
        p,d=stack.pop()
        assert d<32
        r=arb(1)/(1<<(d+1)); z=acb(-sg,(2*p+1)*r)
        attempts+=1
        numerator,N1,N2=F.TN(z,2)
        H,H1,H2der=F.TH(z,2)
        M=F.a+H
        # For |t|<=r the third derivative of the model on the vertical line
        # is controlled by its third moment. Add transfer error on the values.
        RN=abs(N2)*r**2/2+bound3N*r**3/6+EPS
        RM=abs(H2der)*r**2/2+bound3H*r**3/6+EPS
        delta=abs(H1)*r+RM
        lower=abs(M)-delta
        ok=bool(lower>0)
        if ok:
            V=numerator/M; V1=(N1-V*H1)/M
            R=(RN+abs(V)*RM+r*abs(V1)*delta)/lower
            g=V; g1=V1
            for s,c in poles:
                D=z-s; h=abs(D)
                if not bool(h>r+pole_error):
                    ok=False;break
                g-=c/D; g1+=c/D**2
                R+=abs(c)*r*r/(h*h*(h-r))
                R+=pole_error*(1+abs(c)/(h-r))/(h-r-pole_error)
            if ok:
                # The mixed term of the affine polynomial integrates to zero.
                a=abs(g); b=r*abs(g1)
                excess=b*b/3+R*(2*a+b+R)
                if bool(excess<arb('0.05')*a*a+arb('1e-9')):
                    # Extra reserve retained from the old integrator.
                    units=exactcell(2*r*(a*a+excess)*arb('1.0000001'))
                    assert units>0
                    total+=units; leaves.append([p,d,units]);continue
        stack.extend([(2*p+1,d+1),(2*p,d+1)])
    D=max(k for _,k,_ in leaves); last=0
    for p,d,t in leaves:
        assert p<<(D-d)==last
        last+=1<<(D-d)
    assert last==Y<<D and attempts==2*len(leaves)-Y
    # All products finalised as upper endpoints, including the claimed constant.
    I=arb(total)/SCALE
    l2=upper(((I+tail)/F.pi).sqrt())
    majorant=upper(H2.sqrt()*l2/low_a)
    final=outward_float(majorant*arb('1.0000001'))
    assert bool(arb(final)<legacy_C), (final,legacy_C)
    meta=dict(denominator=SCALE,cells=leaves,count=len(leaves),nodes=attempts,Y=Y,
              I=total,tail=exactcell(tail),l2=exactcell(l2),H2=exactcell(H2),
              tvn=exactcell(tvn),bound3N=exactcell(bound3N),bound3H=exactcell(bound3H),
              majorant=exactcell(majorant),result=final)
    return final,meta

