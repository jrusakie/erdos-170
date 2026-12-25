"""Independent check of the Chen--Gu profile and the auxiliary v2dery intervals.

On a fixed overlap cell the density is a polynomial of degree at most 21.
Twenty-two exact integral evaluations determine it by interpolation. We
certify strict signs by dyadically subdividing its Bernstein coefficients.
"""
from pathlib import Path
import math,sys,hashlib
from flint import fmpq as Q, fmpq_poly as P, arb as R, ctx
from disks import need,theta
x=P([0,1])
atom=Q(626600210121,10**12)
b=Q(160189995012,10**12)
d=1-b
w=d-b

def positive(poly,lo,hi):
    f=poly(lo+(hi-lo)*x)
    n=f.degree()
    need(n>=0 and f(0)>0 and f(1)>0,'endpoints')
    coeff=[sum(f[j]*Q(math.comb(k,j),math.comb(n,j)) for j in range(k+1))
           for k in range(n+1)]
    stack=[(coeff,0)]
    count=0
    depth=0
    while stack:
        c,k=stack.pop()
        if min(c)>0:
            count+=1
            depth=max(depth,k)
            continue
        need(k<24 and c[0]>0 and c[-1]>0,'positive Bernstein test')
        l,r=[],[]
        while c:
            l.append(c[0])
            r.append(c[-1])
            c=[(a+b)/2 for a,b in zip(c,c[1:])]
        stack.extend(((l,k+1),(r[::-1],k+1)))
    print('POSITIVE degree',n,'pieces',count,'depth',depth)

def construct():
    coeff=[-423577846263,290387575223,11765259840,-5796017613,203543244,
           666727048,240602158,112563884]
    T=[P([1]),2*x-1]
    while len(T)<len(coeff):T.append(2*T[1]*T[-1]-T[-2])
    f=x*(2-x)+x*(1-x)**2*sum(u*v for u,v in zip(T,coeff))/10**12
    need(f.degree()==10 and f(0)==0 and f(1)==1,'profile')
    h,j=divmod(f.derivative(),1-x)
    need(j==0,'derivative factor')
    positive(h,Q(0),Q(1))
    return [(b,d,f((x-b)/w)),(d,Q(1),P([1]))]

def density(piece,u):
    val=Q(0)
    for l,r,A in piece:
        if l<u<r:val+=A(u)
        for q,s,B in piece:
            left=max(l,q-u)
            right=min(r,s-u)
            if left<right:
                antiderivative=(A*B(x+u)).integral()
                val+=(antiderivative(right)-antiderivative(left))/atom**2
    return val

def interpolate(piece,left,right):
    f,product=P([]),P([1])
    for j in range(1,23):
        u=left+(right-left)*Q(j,23)
        f+=product*((density(piece,u)-f(u))/product(u))
        product*=x-u
    mid=(left+right)/2
    need(f(mid)==density(piece,mid),'additional point')
    return f

def certify(file):
    need(hashlib.sha256(Path(file).read_bytes()).hexdigest()==
      'f96ff93c6071d2feb757a39058cd87a8bf24265002655f28cf6c8597b245ba15','source')
    ctx.prec=192
    ctx.threads=1
    piece=construct()
    gamma=Q(99999999,10**8)
    tighter=Q(9999999984699,10**13)
    need(tighter>gamma>0,'floors')
    knots=[Q(0),b,d,Q(1)]
    cuts=sorted({abs(s-t) for s in knots for t in knots})
    need(cuts==[0,b,w,d,1],'partition')
    for l,r,degree in zip(cuts,cuts[1:],(21,21,11,0)):
        p=interpolate(piece,l,r)
        need(p.degree()==degree,'degree')
        positive(p-tighter,l,r)
    mass=atom+sum(A.integral()(r)-A.integral()(l) for l,r,A in piece)/atom
    cost=mass**2/gamma
    fine=mass**2/tighter
    num=11486917427785951575611071745219515905862879073559791929
    need(cost==Q(num,4713977940944586245580976375978623597750000000000000000),'cost')
    need(fine==Q(num,4713977980871508406856749030182661946691727500000000000),'fine')
    need(fine<cost<Q(2436778,10**6),'upper')
    print('CHEN-GU PASS',cost,'refined',fine)
    t=theta()
    K=2-2*t.cos()
    Z=R(cost-2).sqrt()
    M=R(cost).sqrt()
    A=atom/R(gamma).sqrt()
    need(Q(426768,10**6)<cost-2-Q(77,10000)<Q(434468,10**6),'alpha')
    need(Q(422451,10**6)<Z/M<Q(425506,10**6),'beta')
    need(0<t*b<R.pi()<t<2*R.pi() and t.cos()<(t*b).cos() and Z>A,'geometry')
    forced=2*A*(Z-A)*(1-(t*b).cos())
    need(forced>Q(1,100) and cost-K<Q(24,10000),'circle moment')
    print('MOMENT PASS',forced.str(12),'versus',(cost-K).str(12))
    gap=Q(1,10**8)
    rho=K+R(0).union(R(gap))
    h=Q(1,1000)
    T=gap/((1-t.cos())*h**2)
    a0=(rho-2+2*h-T)/rho.sqrt()
    v2=rho-2+2*h-T-(rho.sqrt()-a0)*(4*h+T/36)/a0
    c=Q(639,1000)
    need(Q(15602,10000)<rho.sqrt()<Q(15604,10000) and a0>Q(2744,10000) and v2>c*c,'mass')
    for j,limit in zip((1,2,3),(-692,99,119)):
        B=R(gap).sqrt() if j==1 else (rho-2+2*(j*t).sin()/(j*t)).sqrt()
        l=1-(9*h*j*t)**2/2
        need(B<l*rho.sqrt() and (B-l*c)/(rho.sqrt()-c)<Q(limit,1000),'trigonometric bounds')
    need(593**2>308*1119,'Cauchy-Schwarz conflict')
    need(K+gap>Q(24344672664,10**10) and fine<Q(24367779134,10**10),'squared')
    need((K+gap).sqrt()>Q(15602779452,10**10) and R(fine).sqrt()<Q(15610182297,10**10),'roots')
    need(fine-K-gap<Q(2310647,10**9),'width')
    print('AUXILIARY INTERVALS PASS')

if __name__=='__main__':certify(sys.argv[1])
