#!/usr/bin/env python3
"""Independent verification of the inputs of the cluster theorem.
Run after the reference and response checks. All knot arithmetic is
rational, all polynomial and integral operations use Arb enclosures.
"""
import argparse
from bisect import bisect_right
from math import comb, factorial
from pathlib import Path
import sys
import time
from flint import fmpq as Q, arb as A, arb_poly as P, ctx

sys.path.insert(0,str(Path(__file__).resolve().parent))
import reference as ref
from reference import dec as D,need
import response
from coercivity import Pieces,knots,pairs,shift,ELL

T = D('.16')
L = D('.11')
C = D('.05')
Z = P()
X = P([0,1])
PAPER = Path(__file__).resolve().parents[1]/'paper'/'sections'


def combine(lo,hi,fun,*functions):
    z = knots(lo,hi,*(f.x for f in functions))
    return Pieces(z,[fun(*(f.at((l+r)/2) for f in functions)) for l,r in pairs(z)])


def clip(f,l,r):
    return combine(l,r,lambda t:t,f)


def op(f,fun):
    return Pieces(f.x,[fun(p) for p in f.p])


def reflect(f):
    return Pieces([-t for t in reversed(f.x)],[p(-X) for p in reversed(f.p)])


def even(f):
    r = reflect(f)
    return combine(-f.x[-1],f.x[-1],lambda a,b:a+b,r,f)


def d(f,n=1):
    for _ in range(n):
        f = op(f,lambda p:p.derivative())
    return f


def move(f,x):
    return Pieces([z-x for z in f.x],[p(X+x) for p in f.p])


def jets(f):
    for a,l,r in zip(f.x,[Z]+f.p,f.p+[Z]):
        yield a,P([q*factorial(j) for j,q in enumerate((r-l)(X+a).coeffs())])


def con(f,g,lo,hi):
    # Derivative jumps of (f*g)' are the Cauchy products of the jumps
    # at pairs of knots with the same sum.
    table={}
    u=list(jets(g))
    for a,p in jets(f):
        for b,q in u:
            if a+b<hi:
                table[a+b]=table.get(a+b,Z)+p*q
    pos,out,acc=[lo],[],P()
    for x,h in sorted(table.items()):
        if x>pos[-1]:
            pos.append(x)
            out.append(acc)
        local=P([0]+[v/factorial(i+1) for i,v in enumerate(h.coeffs())])
        acc=acc+local(X-x)
    return Pieces(pos+[hi],out+[acc])


def corr(f,g,lo,hi):
    return con(reflect(f),g,lo,hi)


def bern(p):
    # (1+x)^n p(1/(1+x)). Include every coefficient, even a zero
    # endpoint. Division by binomial(n,k) gives the reversed array.
    n=max(0,p.degree())
    if not n:
        return [p[0]]
    r=P(p.coeffs()[::-1])(P([1,1]))
    return [r[i]/comb(n,i) for i in range(n+1)]


def interval(f,lo,hi,name,domain=None,err='1e-12'):
    a=A(D(lo))+D(err)
    b=A(D(hi))-D(err)
    g=clip(f,*domain) if domain else f
    for (l,u),p in zip(pairs(g.x),g.p):
        todo=[(p(shift(u-l,l)),0)]
        while todo:
            z,n=todo.pop()
            vals=bern(z)
            if all(a<v<b for v in vals):
                continue
            if n>=24 or not(a<z(0)<b and a<z(1)<b):
                raise ArithmeticError((name,float(l),float(u),n,
                                      z(0).str(16),z(1).str(16),str(lo),str(hi)))
            todo.extend(((z(shift(Q(1,2),j)),n+1) for j in (0,Q(1,2))))


def trace(f,x):
    return f.at(x)(A(x))


def ratio(f,lo,hi,name):
    # f is the ordinary second derivative. Suppress every approximate
    # spurious slope jump, then integrate twice with zero initial data.
    need(f.x[0]==0 and f.x[-1]==T,'quotient range')
    s=f.primitive().primitive()
    for i,side in enumerate((1,-1)):
        k=D(lo)+D('1e-12') if not i else D(hi)-D('1e-12')
        for (u,v),p in zip(pairs(s.x),s.p):
            g=side*(p-k*X**2)
            if u==0:
                # The two initial conditions are imposed exactly.
                need(0 in g[0] and 0 in g[1],'initial conditions')
                g=P(g.coeffs()[2:])
            interval(Pieces([u,v],[g]),0,100,name+' quotient',err=0)


class Fields:
    def __init__(self):
        a,b,h,w,p=ref.load(ref.DATA)
        self.a,self.b=a,b
        for j in range(1,21):
            x=10000*j*b
            need(x-x.floor()>D('1e-4') and x.ceil()-x>D('1e-4'),'break separation')
        # The rational check verifies this particular continuation to 1.2.
        yr=response.polynomials(a,b,h,w,p)
        self.h,self.w,self.p,self.y=[Pieces.convert(k) for k in (h,w,p,yr)]
        self.W=even(self.w)
        self.Y=even(clip(self.y,b,1))
        self.X=combine(b,1,lambda f,g:f+a*g,self.h,self.p)
        self.U=con(self.W,self.h,b-T,1+T)
        self.phi=corr(self.h,self.h,0,1-b)
        self.pp=corr(self.p,self.p,0,1-b)
        self.sh=combine(0,1-b,lambda x,y:x+y,corr(self.p,self.h,0,1-b),corr(self.h,self.p,0,1-b))
        self.zeta=combine(b-L,1+T,lambda x,y:x-y,con(self.W,self.p,b-L,1+T),con(self.Y,self.h,b-L,1+T))
        self.sy=con(self.Y,self.p,b-L,1+L)
        need(b>T and 1+T-b<1 and b-L>0,'supports')

    def derivatives(self):
        y,p,X0,W=self.y,self.p,self.X,self.W
        b=self.b
        # Arguments of all inner functions except W are positive in
        # these ranges. W can be restricted to [-1,1] except in Phi_5
        # at negative arguments, where we need its continuation.
        wext=Pieces.convert(response.coefficients())
        Wext=even(combine(b,D('1.2'),lambda x,y:x+y,self.w,wext))
        # Phi_6 uses |t+s| <= 1-b+.11 < 1 and both signs of t.
        pp=even(self.pp)
        tests={
          1:(corr(p,self.U,-T,T),('-14.023477106','-6.686066694')*2),
          2:(corr(self.phi,y,-T,T),('3.667256998','11.639801885')*2),
          5:(corr(Wext,p,-T,T),('22.031708972','33.496827831','10.670377338','20.156288226')),
          6:(corr(pp,W,-L,L),('36.139997945','37.700628395')*2),
          7:(corr(X0,y,-T,T),('1.085004848','55.689936084','-17.303327014','62.291995088')),
          8:(corr(self.sh,y,-L,L),('-86.990257508','-62.291995087','-62.291995088','-4.968566756')),
          10:(corr(p,y,-T,T),('91.769782935','191.533025956','4.144878444','173.253510727')),
          11:(corr(self.pp,y,-L,L),('16.270816394','99.799996998','-67.685095439','16.270816395'))}
        for j,(f,t) in tests.items():
            n=f.x[-1]
            interval(d(f,2),*t[:2],str(j)+' right',(0,n))
            interval(d(f,2),*t[2:],str(j)+' left',(-n,0))
            print('Phi',j,'pieces',len(f.p),*t,flush=True)
        for j,lo,hi in ((5,'-.855452709','-.855452708'),(7,'19.516783777','19.516783778'),
                        (10,'31.147078968','31.147078969')):
            u=tests[j][0]
            slope=trace(d(u),0)+trace(d(reflect(u)),0)
            need(D(lo)+D('1e-12') < slope < D(hi)-D('1e-12'),'jump '+str(j))
        def val(i):
            return trace(tests[i][0],0)
        V=-val(6)/2-val(5)
        R=val(10)+val(11)
        need(D('2.301765075001')<V<D('2.301765076'),'V two')
        need(D('-12.750070633499')<R<D('-12.750070633401'),'C at zero')
        sig=op(clip(self.phi,0,b),lambda p:p-1)
        ratio(d(corr(sig,y,0,T),2),'-5.656957242','-4.051035900','Phi3')
        ratio(clip(move(d(self.h),b),0,T),'1.531254556','1.638943716','Phi4')
        ratio(clip(move(d(p),b),0,T),'-10.931895162','-9.487340863','Phi9')
        print('Three ratios, three jumps, V2, C(0) verified',flush=True)


def cumulative(f,g,lo,hi):
    # For F/sqrt(lambda) - G sqrt(lambda), precompute the three primitive
    # polynomials on one partition. The exponential error is handled in
    # the squared-norm reserve. Only one weight is needed if F or G is zero.
    b = lo+D('.16')
    need(4*(hi-b)<4 and 4*(b-lo)<4,'exponential argument')
    z=knots(lo,hi,f.x,g.x)
    n=67
    need(Q(2*4**(n+1),factorial(n+1))<D('1e-54'),'exponential tail')
    ex=P([Q(1,factorial(i)) for i in range(n+1)])
    plus=ex(4*(X-b))*ELL
    minus=ex(4*(b-X))*(1/ELL)
    values=[[],[],[]]
    for l,u in pairs(z):
        a,b=f.at((u+l)/2),g.at((u+l)/2)
        for out,w in zip(values,(a*a*minus,b*b*plus,-2*a*b)):
            out.append(w)
    fs=[Pieces(z,y).primitive() for y in values]
    def at(x):
        j=min(len(z)-2,bisect_right(z,x)-1)
        need(z[j]<=x<=z[j+1],'integral outside partition')
        return [v.p[j](A(x)) for v in fs]
    return at


def norm(b,f,g,radius,limit,label):
    # Fixed enlarged interval at each bisection. The integral of the square
    # is convex in the shift once its endpoints are fixed.
    zero=Pieces([b-T,1+T],[Z])
    f,g=f or zero,g or zero
    for f0 in (f,g):
        interval(f0,-999,999,'norm integrand '+label,(b-T,1+T))
    at=cumulative(f,g,b-T,1+T)
    stack=[(-D(radius),D(radius),0)]
    left=b-D('.055')
    right=D('1.055')
    cells=depth=0
    peak=A(0)
    while stack:
        u,v,i=stack.pop()
        a,c,e=[y-x for x,y in zip(at(left+u),at(right+v))]
        def total(t):
            r=A(4*t).exp()
            return r*a+c/r+e
        k=total(u).max(total(v))+A('1e-10')
        if k<D(limit)**2:
            cells+=1
            depth=max(depth,i)
            peak=peak.max(k)
        else:
            if i>=24:
                raise ArithmeticError(('norm '+label,float(u),float(v),k.sqrt().str(13),limit))
            m=(u+v)/2
            stack.extend(((u,m,i+1),(m,v,i+1)))
    print('norm',label,'leaves',cells,'depth',depth,peak.sqrt().str(12),'<',limit,flush=True)
    return cells


def norms(f):
    b=f.b
    row=[
        (d(f.U,2),d(f.phi,2),'.105','13.6299887','ell'),
        (clip(d(f.zeta,2),b,1+T),None,'.105','102.1891494','A'),
        (None,clip(d(f.sh,2),b,1),'.105','23.1142413','r'),
        (None,f.p,'.105','1.9795727','p'),
        (None,f.pp,'.055','0.7424507','pp'),
        (f.y,None,'.105','8.9821328','Y'),
        (f.sy,None,'.055','11.0427675','SpY')]
    print('norm cells',sum(norm(b,*args) for args in row),flush=True)


def constants(f):
    b,a=f.b,f.a
    x=b-D('0.11')
    pb,wb,yb=map(lambda g:trace(g,b),(f.p,f.w,f.y))
    hp=trace(d(f.h),b)
    beta0=wb-a*yb
    interval(f.w,0,'.270051012','w1',(b,D('.2102')))
    interval(f.y,'-5.895824832','5.895824832','ymax',(b,D('.2102')))
    interval(f.p,'.463953619','5.282904405','pmax',(b,D('.37')))
    interval(combine(b,D('.2102'),lambda h,p:h+D('.006212')*p,f.h,f.p),0,'.185524741','hmax')
    interval(d(f.sh),'5.886638','8.827041130','S prime',(x,b))
    interval(d(f.zeta),'2.924436','9.157225922','zeta prime',(x,b))
    need(D('3.856256885801')<beta0<D('3.856256885899'),'beta zero')
    need(0<hp<D('3.062509132999') and 0<hp*a<D('1.918970591999') and
         0<pb*a<D('3.310271986999') and 0<wb*hp*a/2<D('.155368000999'),'data at b')
    need(0<pb<D('5.282904404999') and b>D('.160197160501'),'initial values')
    print('F4--6 and reference constants verified',flush=True)
    # Weighted continuation to .16, using derivative tests next to zero.
    h,p=move(f.h,b),move(f.p,b)
    cut=D('.02')
    for l,u,price in ((0,cut,P([Q(4**i,factorial(i)) for i in range(23)])),
                      (cut,C,P([Q(4**i,factorial(i)) for i in range(23)])),
                      (C,T,P([A(4*C).exp()]))):
        if l==0:
            interval(op(clip(h,l,u),lambda g:(g.derivative().derivative()+
                    8*g.derivative()+16*g)*price),-100,'33.541135012','g2 near')
            interval(op(clip(p,l,u),lambda g:(g.derivative()+4*g)*price),-100,'2.157367301','pi1 near')
        else:
            interval(op(clip(h,l,u),lambda g:hp*X+D('16.498187')*X**2-g*price),0,100,'g2 far')
            interval(op(clip(p,l,u),lambda g:pb+D('.686247')*X-g*price),0,100,'pi1 far')
    need(Q(2,5**23*factorial(23))<D('1e-37'),'F7 exponential')
    print('F7 weighted bounds verified',flush=True)
    # Ordinary derivative jumps. Xtilde uses negative S_h p on the right.
    ell=(wb/a,)
    za=(trace(d(f.zeta),b),wb*pb,-wb/a**2-yb/a)
    xr=(-trace(d(f.sh),b),-pb/a)
    for group,nodes,sgn,tgt in (
            (ell,[1-b],-1,'.3491844'),(za,[b,2*b,1-b],-1,'59.0097665'),
            (xr,[b,1-b],1,'12.0503550')):
        total=A(0)
        for z,node in zip(group,nodes):
            v=max(b-D('.055'),node-D('.105')) if sgn==-1 else min(D('1.055'),node+D('.105'))
            total+=abs(z)*(A(ELL).sqrt()*A(2*(v-b)).exp())**sgn
        need(total+D('1e-12')<D(tgt),'jump sum '+tgt)
        print('jump sum',total.str(14),'<',tgt,flush=True)


def scalars():
    # The decimal bounds are intentionally visible in the paper. These
    # comparisons must work without the inward digits of an Arb midpoint.
    k=D('1.3')*ELL
    g1,g2,X0,pi,p1,r,z,beta=map(D,('3.062509133','16.770567506','3.310271987','5.282904405',
                                    '2.157367301','8.827041130','9.157225922','1.918970592'))
    amin,amax,yl,yu=map(D,('.621922','.630288','3.8562568858','3.8562568859'))
    comparisons=(
        ('25.663279',D('14.023477106')+D('11.639801885')),
        ('-10.353323',-D('6.686066694')-D('3.667256998')),
        ('2.102661',(D('5.656957242')+yu*D('1.638943716')-D('3.953707644')-D('3.818115739'))/2),
        ('-.922354',(D('4.179596219')+D('3.931642486')-D('4.051035900')-yl*D('1.531254556'))/2),
        ('-.824952',(D('33.496827831')+D('20.156288226')-D('1.085004848')+D('17.303327014'))/4-
                     yl*D('9.487340863')/2),
        ('46.745721',(D('37.700628395')+D('86.990257508')+D('62.291995088'))/4),
        ('15.573540',D('31.147078969')/2),
        ('-23.978665',-(D('91.769782935')+D('4.144878444'))/4),
        ('12.853570',(D('67.685095439')-D('16.270816394'))/4),
        ('91.196635',(D('191.533025956')+D('173.253510727'))/4),
        ('29.017704',(D('99.799996998')+D('16.270816395'))/4),
        ('.035017',k*beta*g1/12),('.095877',k*beta*g2/24),
        ('.112552',amax**2*(D('.270051012')+k*D('.185524741'))),
        ('.556406',amax*D('.8827797')),('2.283874',D('2.102661')+k*beta*pi/4),
        ('.024668',k*beta*p1/12),('2.342193',amax**2*D('5.895824832')),
        ('-.741141',-D('.922354')+k*X0*g1/4),
        ('2.337008',z*g1/12),('6.398829',z*g2/24),('1.646292',z*p1/12),
        ('58.839909',D('46.745721')+z*pi/4),('3.681019',z/(4*amin)),('6.200548',yu/amin),
        ('.661556',k*X0*g2/6),('.161071',k*r*g1/12),('.441020',k*r*g2/24),
        ('13.629989',D('13.6299887')),('125.303391',D('102.1891494')+D('23.1142413')),
        ('22.746924',D('2.7220234')+D('20.0249003')),
        ('.239747',D('.3491844')*D('.68658905')),
        ('48.789102',(D('59.0097665')+D('12.0503550'))*D('.68658905')),
        ('.1389',D('.22')*k*r),
        ('-1.90663',-D('2.301765')+D('.006212')*D('12.750071')+D('.006212')**2*D('22.746924')**2/D('.0632')),
        ('-2.12252',-D('2.301765')+D('.004679')**2*D('22.746924')**2/D('.0632')))
    for bound,u in comparisons:
        need(u<D(bound),'rounded coefficient '+bound)
    need(D('.067554958')**2*D('3.9537076')>D('.004679')*yu,'boundary layer')
    need(D('.68658905')**4>Q(2,9),'kink constant')
    need(4*amax*A('.1').cosh()<D('2.533769') and k*X0*A('.2').exp()<D('.2891'),
         'exponential factors')
    print(len(comparisons)+4,'scalar comparisons including V=0 verified',flush=True)


def negatives(f):
    def reject(task,cause):
        try:
            task()
        except ArithmeticError as e:
            need(e.args[0][0]==cause,'wrong negative control')
        else:
            raise ValueError('accepted '+cause)
        print('REJECT',cause)
    # A polynomial with admissible endpoint values and a forbidden interior.
    reject(lambda:interval(Pieces([Q(0),Q(1)],[4*X*(1-X)]),-1,'.99','interior'),
           'interior')
    reject(lambda:interval(d(f.zeta),0,9,'slope at b',(f.b-L,f.b)),'slope at b')
    reject(lambda:ratio(clip(move(d(f.h),f.b),0,T),'1.531255','1.638944','Phi4'),
           'Phi4 quotient')
    reject(lambda:norm(f.b,None,f.p,'.105','0.001','p'), 'norm p')


def main():
    start=time.monotonic()
    ctx.prec=2048
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--norms',action='store_true',help='check norms and constants only')
    parser.add_argument('--scalars',action='store_true',help='check only the final rounding')
    parser.add_argument('--controls',action='store_true')
    opt=parser.parse_args()
    need(not (opt.controls and opt.scalars),'--controls requires complete inputs')
    scalars()
    if opt.scalars:
        return
    f=Fields()
    if not opt.norms:
        f.derivatives()
    constants(f)
    norms(f)
    if opt.controls:
        negatives(f)
    print('INPUTS OK elapsed %.2f s'%(time.monotonic()-start))


if __name__=='__main__':
    main()
