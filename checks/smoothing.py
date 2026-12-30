#!/usr/bin/env python3
"""Independent rational checks of Appendix B, H1, H2 and P1.

Run after reference.py, propagation.py and response.py. The regular second
derivative is formed by the displayed identity, not by differentiating an
approximation to the final integral across a polynomial break.
"""
from math import factorial
from pathlib import Path
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import reference as r
from reference import P,Q,S,dec,need,ranges,say,corr,refine,deriv
from reference_values import trace,witness
from response import mirror,polynomials
from propagation import coefficients


def dd(f):
    return deriv(deriv(f))


def positive(a,b,h,w):
    B,M=int(S*b),16*S//100
    need(B>M and B+M<2*B,'window')
    phi=corr(h,h,0,S)
    U=corr(w,h,0,B)
    A=[(l-B,u-B,z(P([B,1]))) for l,u,z in w if l<B+M]
    E=[(l-B,u-B,z(P([B,1]))) for l,u,z in h if l<B+M]
    D=[(B-u,B-l,z(P([B,-1]))-1) for l,u,z in reversed(phi) if u<=B and l<B]
    C=[(B-u,B-l,1-z(P([B,-1]))) for l,u,z in reversed(U)]
    need(all(f[0][0]==0 and f[-1][1]>=M for f in (A,E,D,C)),'local pieces')
    w0,w1,h1,h2=map(lambda f:trace(f,0),(A,deriv(A),deriv(E),dd(E)))
    coef=w0*a*h1
    need(w1>0 and h2>0 and w0>0 and h1>0 and coef>dec('.31073'),'jet signs')
    # Third derivatives of the exact factors from I(b), with no polynomial
    # differentiation through a jump. All input jet errors are below 1e-20.
    dh=deriv(h)
    I=trace(corr(dh,dd(h),0,S),B)
    D3=I
    E3=(I+trace(dd(h),S-B,-1)/a)/a
    A2,C2=trace(dd(A),0),trace(dd(C),0)
    print('left and right jets',*(say(v,8) for v in (w0,w1,h1,h2,D3,E3,A2,C2)),flush=True)
    # Error in each full expression from replacing the endpoint constants
    # by rational jets is < 1e-14, see Appendix B.
    t=dec('1e-7')
    need(a>dec('.626') and max(abs(A2),abs(C2))<20 and abs(D3)<15 and abs(E3)<46,'jet ranges')
    need((2*dec('1.596')*9)/dec('.626')<46 and (117+dec('1.596')*46)/dec('.626')<310,
         'third derivative and Lipschitz bounds')
    need(max(w0,w1,h1,h2)<10 and 0<a<1,'endpoint bounds')
    mb=a*h1+dec(15)*t
    me=h1+9*t
    top=(-2*a*w1*h2+w0*(D3+117*t)+a*w0*(E3+310*t)
         +max(0,A2+320*t)*mb+max(0,C2+200*t)*me)/24+t*w1*(15+a*46)/120
    limit=(-2*a*w1*h2+w0*D3+a*w0*E3+A2*a*h1+C2*h1)/(24*coef)
    need(dec('2.67495016')+dec('1e-14')<limit<dec('2.67495017')-dec('1e-14'),'limit at zero')
    need(top+dec('1e-14')<dec('.83121') and dec('2.7')*coef-dec('1e-14')>dec('.83898'),'H2 near zero')
    print('H2 near zero <=',say(top+dec('1e-14')),'limit',say(limit),flush=True)
    # For q_e'' use correlations with the ordinary derivative phi''.
    u=corr(w,dd(phi),-M,M)
    v=mirror(u)
    da=corr(mirror(dd(A)),D,0,M)
    ce=corr(mirror(C),dd(E),0,M)
    check=[]
    square=P([0,0,Q(1,S**2)])
    for l,x,(p,q,y,z,c,d,e) in refine(0,M,u,v,da,ce,C,D,deriv(D)):
        theta2=w0*e+w1*d+c*h1+y+z
        f=(p+q-theta2)*Q(1,2)-dec('2.1528')+dec('22.6')*square
        check.append((l,x,f))
    ranges(check,dec('3.42e-5')+dec('1e-20'),10,'H1')
    print('H1 OK pieces',len(check),flush=True)
    # No division by x^4. Include the transfer reserve 1e-27*x in the polynomial.
    da=corr(mirror(A),D,0,M)
    ce=corr(mirror(C),E,0,M)
    target=coef*square*(1+dec('2.7')*square)-dec('.00635')*square**2-P([0,dec('1e-27')/S])
    check=[(l,x,target-p-q) for l,x,(p,q) in refine(S//10**7,11*S//100,da,ce)]
    ranges(check,0,1,'H2 away from zero')
    print('H2 positive interval OK pieces',len(check),flush=True)

def multiplier(a,b,h,w,p,Y,W):
    B,X=int(S*b),6*S//5
    # The first branch is increasing on [b,b+.0002]. On the rest,
    # use a polynomial upper bound for exp(4(x-b)) with argument <4.
    t=P([-4*b+dec('1e-30'),Q(4,S)])
    price=dec('1.3')*dec('.055')*(P([Q(1,factorial(i)) for i in range(29)])(t)
                               +Q(2*4**29,factorial(29)))
    need(4*(1-b)+dec('1e-30')<4 and dec('1e-30')>4*dec('1.463e-33'),'exponential argument')
    ranges(deriv(w),'1.94',3,'slope at left',(B,B+S//1000))
    need(dec('1.94')-dec('.009')*41-dec('.072')*(4*dec('1.66')+dec('.009')*47)>1,
         'positive derivative on initial interval')
    need(1/dec('.6219')+dec('.009')*dec('5.283')<dec('1.66') and
         1/dec('.6219')-dec('.009')*dec('5.283')-dec('3.455')/5000>1,
         'positive part on initial interval')
    need(dec('1.3')*dec('.055')/(1-dec('.0008'))<dec('.072'),'initial price')
    for s,one,two in (('-.0048','.0168451','.2097280'),('-.0047','.0174725',None),
                      ('.0071','.0915004','.2513885'),('.0089','.1027928','.2576901')):
        d=dec(s)
        init=trace(w,B)-d*trace(Y,B)-dec('1.3')*dec('.055')*(1/dec('.6219')-d*trace(p,B))
        need(abs(init-dec(one))<dec('1e-7')-dec('1e-20') and init>dec('.016845')+dec('1e-20'),
             'P1 value at b '+s)
        base=[]
        active=[]
        for l,u,(g,f,z,y) in refine(B+S//10000,S,w,h,p,Y):
            base.append((l,u,g-d*y))
            active.append((l,u,g-d*y-price*(1/dec('.6219')-f-d*z)))
        for fn in (base,active):
            ranges(fn,init+dec('1e-18'),10,'P1 global '+s)
        if two:
            eps=dec('1e-7')-dec('1e-20')
            ext=[(l,u,g-d*y) for l,u,(g,y) in refine(S,X,W,Y)]
            ranges(ext,dec(two)-eps,10,'P1 continuation '+s)
            need(witness(ext,S,X,dec(two)+eps,1),'upper witness '+s)
        print('P1',s,'at b',say(init),flush=True)

def values(a,b,h,w,p,Y,W):
    import re
    sec=(r.HERE.parent/'paper/sections/B-auxiliary.tex').read_text('ascii')
    raw=sec.split(r'\label{tab:auxiliary-values}',1)[0].rsplit(r'\midrule',1)[1].split(r'\bottomrule')[0]
    nums=[re.findall(r'\$(-?\d+\.\d+)\$',' '.join(s.split('&')[1::2])) for s in raw.splitlines() if ' & ' in s]
    need([len(t) for t in nums]==[2]*7+[1],'auxiliary table layout')
    used=set()
    def entry(i):
        need(i not in used,'duplicate entry')
        used.add(i)
        text=nums[(i-1)%8][(i-1)//8]
        return dec(text),dec(10)**(-len(text.split('.')[1]))-dec('1e-18')
    def point(i,x):
        t,d=entry(i)
        need(abs(x-t)<d,'auxiliary table point '+str(i)+' '+say(x))
    def extreme(i,f,lo,hi,sgn):
        t,d=entry(i)
        ranges(f,t-d if sgn==1 else -100,100 if sgn==1 else t+d,'auxiliary range '+str(i),(lo,hi))
        need(witness(f,lo,hi,sgn*t+d,sgn),'auxiliary range witness '+str(i))
    B,X=int(S*b),6*S//5
    # For 0<=t<=6/5 and p supported on [b,1], |t-x|<=6/5.
    near=[q for q in W if q[0]<X]
    k=corr(mirror(near)+near,p,0,X)
    f=corr(mirror(Y)+Y,h,0,X)
    z=[(l,u,g-y) for l,u,(g,y) in refine(0,X,k,f)]
    ph=corr(p,h,0,B)
    hp=corr(h,p,0,B)
    V=[(l,u,q+x) for l,u,(q,x) in refine(0,B,ph,hp)]
    pp=corr(p,p,B,S)
    u=trace(Y,B)
    j=trace(w,B)
    c=trace(p,B)
    zb=trace(z,B)
    vb=trace(V,B,-1)
    point(1,u)
    extreme(2,Y,B,X,-1)
    point(3,trace(Y,S,1))
    point(4,trace(Y,X,-1))
    point(5,trace(deriv(Y),B))
    point(6,-zb)
    extreme(7,z,B,X,-1)
    extreme(8,z,0,B,1)
    point(9,trace(deriv(z),B))
    point(10,j*c)
    point(11,-j/a**2-u/a)
    point(12,r.inner(Y,p)+r.inner(Y,pp))
    point(13,-a*c)
    extreme(14,V,0,B,1)
    point(15,vb)
    need(len(used)==15 and abs(zb-(a*u-j))<dec('1e-22') and abs(vb+a*c)<dec('1e-22'),'common traces')
    # To certify a location, uniform error alone would not suffice.
    # Prove a one-sided slope in the adjacent interval and separate all
    # other points from the value at the proposed endpoint.
    T=S//10**6
    m=dec('1e-7')
    ranges(deriv(Y),1,40,'Y initial',(B,B+2*T))
    ranges(Y,u+m,6,'Y gap',(B+T,X))
    ranges(deriv(Y),-40,-1,'Y at one',(S,S+2*T))
    ranges(deriv(Y),-40,-1,'Y at 6/5',(X-2*T,X))
    ranges(Y,trace(Y,X,-1)+m,trace(Y,S)-m,'Y continuation',(S+T,X-T))
    ranges(deriv(z),1,100,'zeta near b',(B-2*T,B+2*T))
    ranges(z,-10,zb-m,'zeta left',(0,B-T))
    ranges(z,zb+m,10,'zeta right',(B+T,X))
    ranges(deriv(V),1,100,'S near b',(B-2*T,B))
    ranges(V,-10,vb-m,'S left',(0,B-T))
    ranges(Y,-6,dec('5.3812806714'),'isolated maximum left',(B,6876*S//10000))
    ranges(Y,-6,dec('5.3812806714'),'isolated maximum right',(6877*S//10000,X))
    print('15 table entries and endpoint comparisons OK',flush=True)

def main():
    start=time.monotonic()
    a,b,h,w,p=r.load(r.DATA)
    positive(a,b,h,w)
    Y=polynomials(a,b,h,w,p)
    W=w+coefficients()
    multiplier(a,b,h,w,p,Y,W)
    values(a,b,h,w,p,Y,W)
    print(f'SMOOTHING OK elapsed={time.monotonic()-start:.2f} s')


if __name__=='__main__':
    try:
        main()
    except (ValueError,TypeError,ArithmeticError,OSError) as exc:
        sys.exit('SMOOTHING FAIL '+str(exc))
