#!/usr/bin/env python3
"""Independent reference calculations for the gap and excess estimates.

No prior numerical result is imported. Rational knots, outward Arb
enclosures and the printed margins suffice. See Appendices H and I.
"""
import argparse
from math import factorial
from pathlib import Path
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from cluster_inputs import (A,P,Q,D,X,ctx,Fields,clip,combine,con,corr,interval,
    d,trace,even,pairs,Pieces,response,need,ELL,L,T,C,reflect,op)
from coercivity import integ

MARGIN = D('1e-12')


def bound(v,h,name,margin=MARGIN):
    need(v+margin < D(h),name+' upper '+v.str(16)+' vs '+str(h))


def corner(z,low,high,name):
    bound(z,high,name)
    bound(-z,-D(low),name)


def at(f,z):
    return f.at(z)(A(z))


def jumps(f):
    for x,p,q in zip(f.x[1:-1],f.p,f.p[1:]):
        yield x,(q-p)(A(x))


def variations(f):
    return sum((abs(j) for x,j in jumps(f)),A(0))


def columns(f):
    b = f.b
    wh = Pieces.convert(response.coefficients())
    w = combine(b,D('1.2'),lambda x,y:x+y,f.w,wh)
    W = even(w)
    f.outer = w
    f.ext = W
    for name,q,low,high,stop in (
            ('local W1',d(w),'1.943627','2.769946',b+D('.12')),
            ('local W2',d(w),-3,'2.913023',b+D('.17')),
            ('local Y1',d(f.y),'-28.695632','28.695632',b+D('.17')),
            ('local Y',f.y,-6,'-3.146189',b+D('.12')),
            ('local p',f.p,'1.409749','5.282905',b+D('.17')),
            ('W1',d(w),'-2.920980','2.920980',D('1.17')),
            ('Y1',d(f.y),'-36.368699','36.368699',D('1.2')),
            ('h1',d(f.h),'-3.454309','3.454309',1),
            ('p1',d(f.p),'-24.289079','24.289079',1),
            ('W',w,'.161928','1.298276',D('1.11')),
            ('Y',f.y,'-5.895825','5.895825',D('1.2')),
            ('p',f.p,'-5.282905','5.282905',1)):
        interval(q,low,high,name,(b,stop))
    print('H window PASS 12 intervals, W slope checked to 1.17',flush=True)
    wb, yb, pb = [at(z,b) for z in (w,f.y,f.p)]
    a=A(f.a)
    corner(wb,'.161928485','.161928486','W(b)')
    corner(yb,'-5.895824832','-5.895824831','Y(b)')
    corner(pb,'5.282904404','5.282904405','p(b)')
    corner(1/a,'1.595912488','1.595912489','h(1)')
    corner(-1/a**2,'-2.546936672','-2.546936671','p(1)')
    a0,a1,cap,g = map(D,('.621922','.630288','.6328125','.004416'))
    need(a0>0 and a0-f.a>D('-.004679') and cap-f.a<D('.006212'),'box projection')
    for ap in (D('-.004679'),D('.006212')):
        corner(wb-ap*yb,'.13434','.19856','W alpha')
        corner(1/a-ap/a**2,'1.58009','1.60783','h alpha')
    for u in (a0,a1):
        bound((g+(u-a)**2/u)/a**2,'.011338','d1')
    cubic=(-2*A(b)).exp()*D('5.9053e-4')+(4*(D('.555')-A(b))).cosh()*D('2.4125e-4')
    bound(cubic,'1.0386765e-3','excess cost')
    need(2*b-D('.11')>D('.21'),'excess cutoff')
    print('H traces, boxes and excess PASS',cubic.str(15),flush=True)


def norm2(q,b,stop,power,limit,name):
    # Bound the error in the exponential by integrating its uniform
    # remainder against the square. No floating point quadrature.
    r=clip(d(q,2),b,stop)
    m=D('4.04')
    n=72
    need(4*(stop-b)<m and m/(n+2)<Q(1,2),'exponential argument')
    err=2*m**(n+1)/factorial(n+1)
    t=P([Q(1,factorial(i)) for i in range(n+1)])(4*power*(X-b))+err
    weighted = r.integral(lambda v:v*v*t)*(ELL**power)
    need(weighted>0,'positive integral')
    value=weighted.sqrt()
    print('H regular norm',name,value.str(16),flush=True)
    bound(value,limit,name)


def weighted(f):
    b=f.b
    for name,q,lim,mode,cap,start,mid,end in (
            ('W',f.outer,'15.2291',-1,D('1.17'),'1.943628',0,'.412422'),
            ('Y',f.y,'170.0395',-1,D('1.17'),'17.715991','1.365228','13.699915'),
            ('h',f.h,'3.3682',1,1,'3.062510',0,0),
            ('p',f.p,'35.2591',1,1,'18.974682',0,'13.455223')):
        z=d(clip(q,b,min(1+T,cap)))
        bound(abs(at(z,b)),start,name+' left slope')
        allowed={2*b:mid,1-b:end}
        other=A(0)
        for t,v in jumps(z):
            if allowed.get(t,0):
                bound(abs(v),allowed[t],name+' slope jump')
            else:
                other+=abs(v)
        bound(other,'1e-24',name+' residual jumps',0)
        if cap==1:
            bound(abs(z.p[-1](1)),'1e-24',name+' final slope',0)
        norm2(q,b,cap,mode,lim,name)
    print('H weighted norms and derivative jumps PASS',flush=True)


def check_smooth(q,cap,jump,name,ends=False):
    interval(d(q,2),-D(cap),cap,name)
    v=variations(d(q))
    if ends:
        v+=abs(at(d(q),q.x[0]))
    bound(v,jump if jump else '1.1e-30',name+' derivative variation',MARGIN if jump else 0)
    bound(variations(q),'1.1e-30',name+' value variation',0)


def smooth(f):
    b=f.b
    lo=-L
    hi=b+L
    W=f.ext
    # Here we need W at both signs up to absolute value 1.16.
    U=con(W,f.h,-T,hi)
    R=con(W,f.p,-T,hi)
    for name,z,cap,jump in (
            ('U initial',clip(U,lo,hi),'8.35920',0),
            ('Wp initial',clip(R,lo,hi),'33.49683','.855453'),
            ('Yh',corr(f.y,f.h,-T,hi),'65.04010',0),
            ('Yp',corr(f.y,f.p,-T,hi),'191.53303','31.147079'),
            ('Wh',clip(U,-T,T),'8.35920',0),
            ('Wp',clip(R,-T,T),'33.49683','.855453'),
            ('U final',clip(f.U,b-L,1+L),'8.11135','.258424'),
            ('zeta',clip(f.zeta,b-L,1+L),'82.83283','9.852252'),
            ('SpY',f.sy,'230.05697','46.163372')):
        check_smooth(z,cap,jump,name)
    for name,q,cap,jump in (
            ('wc',clip(f.outer,b,1+T),'12.94500','2.356050'),
            ('yc',clip(f.y,b,1+T),'152.08937','32.781134'),
            ('hc',f.h,'8.79791','3.062510'),
            ('pc',f.p,'92.62644','32.429905')):
        check_smooth(q,cap,jump,name,True)
    print('H smooth-window PASS 13 second derivatives with one-sided slopes',flush=True)


def perturb(f):
    b,a=A(f.b),A(f.a)
    q=lambda x:A(D(x))
    delta=q('.055')
    v=q('.95')*(delta/358)**2
    s2=q('11.6')*v/q('.95')
    t2=s2+2*v
    s,t=s2.sqrt(),t2.sqrt()
    A1,A2,B3=map(q,('1.08','.0007','.000003'))
    lam=lambda z:q('.055')*(4*(z-b)).exp()
    ks=q('1.3')
    def sizes(dx):
        return (((4*dx).exp()-(-4*(1-b+dx)).exp())/(4*q('.055'))).sqrt(),(
            (lam(1+dx)-lam(b-dx))/4).sqrt()
    n,p=sizes(delta)
    n2,p2=sizes(2*delta)
    w1,w2=lam(q('1.16')).sqrt(),1/lam(b-q('.16')).sqrt()
    w3,w4=lam(1+delta).sqrt(),1/lam(b-delta).sqrt()
    i,j,k=lam(b).sqrt(),lam(1).sqrt(),(4*delta).exp()
    EJ=(A1*(A2/2+k*B3)).sqrt()
    EK=(A2*B3*k).sqrt()
    Ae=A1+2*(2*delta).exp()*A2
    mu=1/(32*v).sqrt()
    g=lambda y:(4*y).exp()/4-mu*y
    # A tangent-free bound for the positive part. On this interval
    # g is strictly decreasing. A rational bracket suffices.
    l,r=Q(0),C
    need(mu>(4*A(C)).exp() and g(A(r))<0,'decreasing positive part')
    for _ in range(50):
        m=(l+r)/2
        if g(A(m))>0:
            l=m
        else:
            r=m
    l,r=A(l),A(r)
    need(g(l)>0 and g(r)<0,'dual bracket')
    E1=(2*(mu*v+((4*l).exp()-1)/16-mu*l*l/2+(r-l)*g(l))).sqrt()
    E2=((4*A(C)).exp()*v*(v/2).sqrt()).sqrt()
    for z,cap in zip((v,s2,s,t,w3,w4,EJ,EK,Ae,E1,E2),('2.2422444e-8','2.737899e-7',
            '5.23250e-4','5.64478e-4','1.404098','4.759826','.0195458','5.1155e-5',
            '1.081563','.0102922','1.70289e-6')):
        bound(z,cap,'small parameters',D('1e-18'))
    # For jumps counted at both signs use actual one-sided limits.
    for name,z,c0,c1 in (('W',f.outer,'.323857','4.712099'),('Y',f.y,'11.791650','65.562267')):
        bound(2*abs(at(z,f.b)),c0,name+' two jumps')
        der=d(clip(z,f.b,1+T))
        bound(2*(variations(der)+abs(at(der,f.b))),c1,name+' slope jumps twice')
    bound(at(f.p,f.b)+1/a**2,'7.829842','p two jumps')
    # alpha' enters E_M, E, C through its absolute value. E_Xi also
    # contains the norm of two affine traces on each half-interval.
    wb,yb,pb=[at(z,f.b) for z in (f.outer,f.y,f.p)]
    for x in (q('.621922')-a,A(0),q('.6328125')-a):
        u=abs(x)
        go=q('2.356050')+q('32.781134')*u
        gi=q('3.062510')+q('32.429905')*u
        ho=q('12.94500')+q('152.08937')*u
        hi=q('8.79791')+q('92.62644')*u
        em=2*(EJ*w1*u*pb+EK*(go/i+w1*gi)+B3/2*(ho*n+hi*p))
        ex=Ae*(E1*(((wb-x*yb)/i+u*pb*i)**2+((1/a-x/a**2)*j)**2).sqrt()+
                  E2*(w2*go+w1*gi)+v*(ho*n2+hi*p2))
        e=(A1*A2/2).sqrt()*(w4*(q('.323857')+q('11.791650')*u)+
                    2*w3*(q('1.595913')+q('7.829842')*u))+(
                    A2*B3).sqrt()*(w4*(q('4.712099')+q('65.562267')*u)+2*w3*gi)+(
                    B3/2)*(ho*n+2*hi*p)
        ec=((q('8.11135')+u*(q('82.83283')+u*q('230.05697')))*s2+
            (q('.258424')+u*(q('9.852252')+u*q('46.163372')))*s)/2
        print('H small E_M E_Xi E_L E_E E_C',*(z.str(11) for z in (em,ex,em+ex,e,ec)),flush=True)
        for z,cap in zip((em,ex,em+ex,e,ec),('.0040348','.0241206','.0281554','.128143','8.53e-5')):
            bound(z,cap,'small errors')
    # Cell-free upper brackets for the four displacement terms.
    up=q('.6328125')-a
    J01=q('.004416')
    for xi,cap in ((0,'.0644'),('.001','.0204'),('.005','.000830')):
        pp,rr=(s*0+1)/2,t/2
        pt,rt=pp,rr
        ps,rs=pp,s/2
        if xi:
            r=q(xi)
            pt,rt=t2/(2*r*r),t2/(8*r)
            ps,rs=s2/(2*r*r),s2/(8*r)
        c1=((wb-up*yb)*pt+(q('2.913023')+q('28.695632')*up)*rt+
            ks*i*i*(4*A(C)).exp()*(up*q('5.282905')*pt+q('3.454309')*rt))
        c2=((wb+ks*i*i*up*q('5.282905')+up*q('5.895825'))*ps+
                 (q('2.769946')+ks*i*i*q('3.454309'))*rs)
        # Both coefficients are positive. The upper face has a1+gamma=81/128.
        for ga in (J01,q('.6328125')-q('.630288')):
            bound((q('.6328125')-ga)*c1+ga*c2,cap,'J('+str(xi)+')')
    tail=(D('.72'),Q(1))
    for z,lo,hi in ((f.h,'1.536804','1.595913'),(f.p,'-3.580700','3.580700'),
                    (d(f.h),'-1.006153','1.006153'),(d(f.p),'-13.455223','13.455223')):
        interval(z,lo,hi,'terminal profile',tail)
    def eps(c,j=0,u=s):
        return ((s2+u**2)*q(c)+(s+u)*q(j))/2
    for low,ab,d1,phi in (('-.004679','.00575','.011338','.094'),
                          ('.00575','.006212','.01131','.079')):
        v0,u,z,pm=map(q,(low,ab,d1,phi))
        pay=q('.621922') if v0<0 else a+v0-J01
        for price in (pay,q('.630288')):
            bound((J01+(price-a)**2/price)/a**2,d1,'d1 terminal')
            for h in (q('1.536804'),q('1.595913')):
                bound(abs(1/price-h)+u*q('3.580700'),phi,'terminal phi')
        e=eps('8.35920')+u*eps('33.49683','.855453')+eps('8.35920',0,t)+(
            u*eps('33.49683','.855453',t)+u*eps('65.04010',0,t)+
            u*u*eps('191.53303','31.147079',t))
        e+=q('.19856')*((q('3.454309')+u*q('24.289079'))*s2+u*q('5.282905')*s)
        x0=z*(lam(1)-lam(1-b))/4
        xs=k*lam(1)*((4*b+16)*pm+2*q('1.006153')+2*u*q('13.455223'))
        e+=(1/a-v0/a**2)*(2*(4*delta).cosh()*x0*s2+ks/2*(xs*s2+lam(1)*z*s))
        bound(e,'2.66e-5','epsilon n')
        print('H small epsilon_n',low,ab,e.str(15))
    print('H small constants PASS',flush=True)


def controls(f):
    bad=Pieces([Q(0),Q(1,2),Q(1)],[P([1]),P([1])+X-Q(1,2)])
    for name,run in (
            ('value',lambda:corner(at(f.w,f.b),'.161928486','.161928487','value')),
            ('slope',lambda:check_smooth(bad,'1','.99','slope')),
            ('misplaced',lambda:check_smooth(Pieces(bad.x,[P([1]),P([2])]),1,1,'misplaced')),
            ('smallnorm',lambda:norm2(f.h,f.b,1,1,'3.3681','smallnorm'))):
        try:
            run()
        except (ValueError,ArithmeticError) as e:
            need(name in str(e),'unexpected control '+name)
        else:
            raise RuntimeError('accepted '+name)
    print('H INPUT CONTROLS PASS 4 rejections')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls',action='store_true')
    args=parser.parse_args()
    ctx.prec=2048
    start=time.monotonic()
    f=Fields()
    columns(f)
    weighted(f)
    smooth(f)
    perturb(f)
    if args.controls:
        controls(f)
    print('GAP INPUTS PASS %.2f s'%(time.monotonic()-start))


if __name__=='__main__':
    main()
