#!/usr/bin/env python3
"""A separate check of the gap and excess contributions by translation.
The coefficient calculations use exact rational knots and Arb polynomials.
"""
import argparse
from math import factorial
from pathlib import Path
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from cluster_inputs import (A,P,Q,D,X,ctx,Fields,clip,combine,con,corr,interval,
    d,trace,even,Pieces,response,need,ELL,L,T,reflect,op,move)
import translation_kernels
import translation_budget

Z=P()
O=Q(1)
U=(D('-.004679'),D('.006212'))
H=D('.055')
EXT=D('1.2')


def const(lo,hi,val=1):
    return Pieces([lo,hi],[P([A(val)])])


def add(*q):
    l,r=q[0].x[0],q[0].x[-1]
    need(all(f.x[0]==l and f.x[-1]==r for f in q),'domains')
    return combine(l,r,lambda *v:sum(v,Z),*q)


def mul(p,q):
    return combine(max(p.x[0],q.x[0]),min(p.x[-1],q.x[-1]),lambda a,b:a*b,p,q)


def times(f,x):
    return op(f,lambda z:z*x)


def mix(f,g,x):
    return add(f,times(g,x))


def aff(f,x,y):
    return op(f,lambda z:z*x+y)


def square(f):
    return op(f,lambda z:z*z)


def at(f,x):
    if x==f.x[-1]:
        return f.p[-1](A(x))
    return trace(f,x)


def scaled(f,x):
    return Pieces([Q(z)/x for z in f.x],[p(X*x) for p in f.p])


class Zero:
    def __init__(self,f):
        self.f=f
        b=f.b
        self.b=b
        self.m=A(f.a)+f.h.integral()
        self.l,self.r=b-H,1+H
        l,r=self.l,self.r
        self.start=time.monotonic()
        self.one=const(l,r)
        need(b>T and 1-b+2*H<1 and r-b<O,'shifted supports')
        n=48
        need(Q(2*4**(n+1),factorial(n+1))<D('1e-32'),'exponential remainder')
        R=P([Q(1,factorial(i)) for i in range(n+1)])
        self.M=Pieces([l,r],[R(4*(b-X))*(1/ELL)])
        self.B=Pieces([l,r],[R(4*(X-b))*ELL])
        self.wext=Pieces.convert(response.coefficients())
        self.ow=combine(b,r,lambda x,y:x+y,f.w,self.wext)
        self.evenY=even(clip(f.y,b,1))
        # Decompose the directions as a/sqrt(Lambda) + b*sqrt(Lambda).
        p=d(f.w)
        q=d(f.h)
        c=trace(f.w,b)
        w=aff(f.w,1,-c)
        y=add(w,times(clip(move(w,-b),b,1),-1))
        z=add(clip(move(f.h,b),b,1),clip(const(1-b,1,1/f.a),b,1),times(f.h,-1))
        self.omega=[self.projector(p,q),self.projector(y,z)]
        def gram(u,v):
            top,bot=self.omega[v]
            a,b=((p,q),(y,z))[u]
            return mul(a,top).integral()+mul(b,bot).integral()
        self.n1=gram(0,0).sqrt()
        self.ip=gram(0,1)/self.n1
        self.n2=(gram(1,1)-self.ip**2).sqrt()
        for v,h in zip((self.n1,self.ip,self.n2),('5.725347019','.692379399','.288523568')):
            need(D(h)<v<D(h)+D('1e-9'),'projector')
        print('projection constants',*(x.str(12) for x in (self.n1,self.ip,self.n2)),flush=True)

    def projector(self,p,q):
        return add(mul(p,self.M),q),add(p,mul(q,self.B))

    def cost(self,norm,ip,budget):
        r,r1,r2=(D(s) for s in budget)
        wx=1/(4*r)-1/(4*(r+r1))
        wy=1/(4*r)-1/(4*(r+r2))
        u=times(ip[0],1/self.n1)
        v=times(mix(ip[1],u,-self.ip),1/self.n2)
        return add(times(norm,1/(4*r)),times(square(u),-wx),times(square(v),-wy))

    def gap(self,u):
        f,b,l,r=self.f,self.b,self.l,self.r
        # The two subtracted constants leave one finite left support and
        # one finite right support. All shifts below have positive length.
        w=mix(self.ow,clip(f.y,b,r),-u)
        o=aff(w,1,-at(w,b))
        h=mix(f.h,f.p,u)
        g=aff(clip(h,l,1),1,-(1/f.a-u/f.a**2))
        oi=corr(o,g,0,2*b)
        z=mul(self.M,square(o)).integral()+mul(self.B,square(g)).integral()-2*mul(o,g).integral()
        norm=add(const(0,b,z),corr(square(o),self.M,0,b),corr(self.B,square(g),0,b),
                 times(corr(o,mul(o,self.M),0,b),-2),times(corr(mul(self.B,g),g,0,b),-2),
                 times(clip(oi,0,b),4),times(scaled(oi,2),-2))
        ip=[add(const(0,b,mul(o,a).integral()-mul(g,y).integral()),
                times(corr(o,a,0,b),-1),corr(y,g,0,b)) for a,y in self.omega]
        out=self.cost(norm,ip,('.010','.5','.20'))
        need(abs(at(out,0))<D('1e-40'),'zero displacement')
        print('gap',len(out.p),'%.2fs'%(time.monotonic()-self.start),flush=True)
        return out

    def excess(self,u):
        f,l,r=self.f,self.l,self.r
        o=aff(mix(f.W,self.evenY,-u),-1,1/self.m)
        h=mix(f.h,f.p,u)
        norm0=add(con(self.M,square(o),l,r),con(self.B,square(h),l,r),
                  times(con(self.one,mul(o,h),l,r),2))
        norm1=corr(self.B,square(h),l,r)
        ip0=[add(con(a,o,l,r),con(y,h,l,r)) for a,y in self.omega]
        ip1=[corr(y,h,l,r) for a,y in self.omega]
        budget=('.00894','.3','.05')
        out=self.cost(norm0,ip0,budget),self.cost(norm1,ip1,budget)
        print('excess',*(len(x.p) for x in out),'%.2fs'%(time.monotonic()-self.start),flush=True)
        return out


def functions(z,u):
    f,b=z.f,z.b
    w=combine(b,EXT,lambda a,v,r:a+v-u*r,f.w,z.wext,f.y)
    c=at(w,b)
    H=mix(f.h,f.p,u)
    wc=aff(w,1,-c)
    d0=corr(w,H,-T,T)
    r=corr(wc,H,-L,b+L)
    c0=add(aff(clip(f.U,b,1),-1,1),times(clip(f.zeta,b,1),-u),times(clip(f.sy,b,1),u*u))
    return d0,r,c0


def variation(f):
    return sum((abs((r-l)(A(x))) for l,r,x in zip(f.p,f.p[1:],f.x[1:-1])),A(0))


def polar(f0,fm,f1):
    return add(times(fm,2),times(add(f0,f1),-Q(1,2)))


def smooth(z):
    triples=[functions(z,u) for u in (U[0],sum(U)/2,U[1])]
    for k,(g,h,c) in enumerate([triples[0],[polar(*t) for t in zip(*triples)],triples[-1]]):
        # Values are continuous convolutions. Include all interior derivative
        # jumps, irrespective of how close adjacent knots are.
        interval(d(g,2),-9,10,'D curvature',err='1e-8')
        need(variation(d(g))<D('.00653'),'D slopes')
        interval(d(h,3),-40,32,'R third full',err='1e-8')
        interval(d(h,3),-40,20,'R third local',(-L,T),err='1e-8')
        need(variation(d(h))<D('1e-22'),'R slope jumps')
        need(variation(d(h,2))<D('.86'),'R curvature full')
        need(variation(d(clip(h,-L,T),2))<D('.065'),'R curvature local')
        # Work with the continuous representative at zero.
        t=op(clip(h,0,z.b),lambda p:at(h,0)-p-D('3.42')*X**2+D('.00061')*X)
        interval(t,'-1e-16',1,'R decrease',err='1e-20')
        interval(c,'.083',3,'C0',err='1e-8')
        print('POTENTIAL PASS Bernstein control',k,'D, R, C0',flush=True)


def direct(z,u,g,e1,e2):
    """Point checks with the square-root weights and unexpanded residuals.
    Repartition the functions of r at fixed x,t. No convolution identity
    is used in this calculation.
    """
    f,b,l,r=z.f,z.b,z.l,z.r
    ex=P([Q(1,factorial(i)) for i in range(55)])
    wm=ex(2*(b-X))*(1/A(ELL).sqrt())
    wp=ex(2*(X-b))*A(ELL).sqrt()
    def weighted(a,c):
        return combine(l,r,lambda t,v:t*wm+v*wp,a,c)
    wc=aff(f.w,1,-at(f.w,b))
    h=add(clip(move(f.h,b),b,1),clip(const(1-b,1,1/f.a),b,1))
    v1=weighted(d(f.w),d(f.h))
    v2=weighted(mix(wc,clip(move(wc,-b),b,1),-1),mix(h,f.h,-1))
    def dot(v,w):
        return mul(v,w).integral()
    def unit(v):
        return times(v,1/dot(v,v).sqrt())
    v1=unit(v1)
    v2=unit(mix(v2,v1,-dot(v1,v2)))
    def compare(v,cost,x,share):
        a,b=dot(v,v1),dot(v,v2)
        rest=mix(mix(v,v1,-a),v2,-b)
        d0,d1,d2=map(D,share)
        y=dot(rest,rest)/(4*d0)+a*a/(4*(d0+d1))+b*b/(4*(d0+d2))
        need(abs(at(cost,x)-y)<D('1e-22'),'direct projection '+str(x))
    w=mix(z.ow,clip(f.y,b,r),-u)
    wc=aff(w,1,-at(w,b))
    hu=mix(f.h,f.p,u)
    hi=add(clip(hu,l,r+b),clip(const(1,r+b,1/f.a-u/f.a**2),l,r+b))
    for x in (Q(0),D('.02'),D('.073'),b):
        a=combine(l,r,lambda p,q:p-q,wc,move(wc,-x))
        y=combine(l,r,lambda p,q:q-p,hi,move(hi,x))
        compare(weighted(a,y),g,x,('.010','.5','.20'))
    for t in (l,b,D('.43'),r):
        a=combine(l,r,lambda p,q,s:1/z.m-p+u*(q+s),
                  move(f.W,-t),move(reflect(f.y),-t),move(f.y,-t))
        v=weighted(a,move(reflect(hu),-t))
        w=op(clip(move(hu,t),l,r),lambda p:wp*p)
        compare(v,e1,t,('.00894','.3','.05'))
        compare(w,e2,t,('.00894','.3','.05'))
    print('DIRECT CROSS-CHECK PASS 12 shifted products',flush=True)


def controls(g,e1,e2):
    for tag,run in (
            ('raised constant at zero',lambda:interval(op(g,lambda p:p+D('.1')-(D('.005')+6*X)**2),-1,0,'raised constant at zero')),
            ('price cap',lambda:interval(g,-1,D('.5')**2,'price cap')),
            ('minus cap',lambda:interval(e1,-1,8,'minus cap')),
            ('plus cap',lambda:interval(e2,-1,6,'plus cap'))):
        try:
            run()
        except ArithmeticError as msg:
            need(tag in str(msg),'wrong rejection')
        else:
            raise RuntimeError('accepted '+tag)
    print('TRANSLATED COSTS CONTROLS PASS 4 rejections',flush=True)


def estimates(z,u,test):
    g=z.gap(u)
    e1,e2=z.excess(u)
    interval(g,-1,D('.74')**2,'gap absolute',err='1e-8')
    interval(op(g,lambda p:p-(D('.005')+6*X)**2),-1,0,'gap affine',err='1e-8')
    interval(e1,-1,D('4.5')**2,'excess minus',err='1e-8')
    interval(e2,-1,D('3.6')**2,'excess plus',err='1e-8')
    if test:
        direct(z,u,g,e1,e2)
        controls(g,e1,e2)
    print('TRANSLATED COSTS PASS u',str(u),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls',action='store_true')
    test=parser.parse_args().controls
    ctx.prec=2048
    started=time.monotonic()
    z=Zero(Fields())
    smooth(z)
    for u in U:
        estimates(z,u,test)
    translation_kernels.profiles()
    translation_budget.budget()
    print('TRANSLATIONS PASS %.2fs'%(time.monotonic()-started))


if __name__=='__main__':
    main()
