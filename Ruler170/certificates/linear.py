"""Independent exact check of the upper endpoint in anonymous v2dery, §7.2.
One product of the knot polynomial suffices for all piece overlaps.
Use python-flint for the integer product only. The proof uses the last vector.
"""
from pathlib import Path
import hashlib,sys,time
from fractions import Fraction as Q
import flint
from flint import fmpz_poly,ctx

def need(ok,msg):
    if not ok: raise ArithmeticError(msg)

def six_integrals(v):
    """6n times the integral of a linear interpolant times its d-shift.
    On a cell the two endpoint basis functions have Gram matrix
    [[2,1],[1,2]]/(6n). Collect terms at lags d-1,d,d+1 and trim ends.
    """
    n=len(v)-1
    if not any(v):return [0]*(n+1)
    w=(fmpz_poly(v)*fmpz_poly(v[::-1])).coeffs()
    t=list(map(int,w[n:]))+[0]*(2*n+2-len(w))
    a,b=v[0],v[-1]
    result=[4*t[0]+2*t[1]-2*a*a-2*b*b]
    result.extend(4*t[d]+t[d-1]+t[d+1]-a*(2*v[d]+v[d-1])-b*(2*v[n-d]+v[n-d+1])
                  for d in range(1,n+1))
    return result

def direct(v):
    n=len(v)-1
    def cell(j,d):
        a,b=v[j:j+2]
        c,e=v[j+d:j+d+2]
        return a*(2*c+e)+b*(c+2*e)
    return [sum(cell(j,d) for j in range(n-d)) for d in range(n+1)]

def controls():
    for v in ([3,1],[0,2,3,7,5,0],[6,1,1,5,9,0,2],[0,0,1,0,0],[1,0,0],[0,0,0]):
        need(six_integrals(v)==direct(v),'endpoint correction')
    # Matrix inverse on the cubic Bernstein basis, at parameters 0,1/3,2/3,1.
    inv=[[18,0,0,0],[-15,54,-27,6],[6,-27,54,-15],[0,0,0,18]]
    mat=[[(3-i)**3,3*i*(3-i)**2,3*i*i*(3-i),i**3] for i in range(4)]
    for i in range(4):
        for j in range(4):
            need(sum(inv[i][k]*mat[k][j] for k in range(4))==486*(i==j),'cubic inverse')
    return inv

def certify(file):
    need(hashlib.sha256(Path(file).read_bytes()).hexdigest()==
      '8a045cda3f180505a54d19724c5c6f559bdc8d5929e1bc1b72db5fde68efea4d','source')
    ctx.threads=1
    print('EXACT',flint.__version__,flint.__FLINT_VERSION__,ctx.threads)
    inv=controls()
    print('GRAM and CUBIC PASS')
    n,U=32768,10**14
    a=Q(6266031,10**7)
    def den(m,s):return 6*m*s*s*a.numerator**2
    D=den(n,U)
    d2=a.denominator**2
    v=[0]*(n+1)
    start=time.monotonic()
    for j in range(155):
        raw=six_integrals(v)
        v=[(2*x+max(0,(U*(D-h*d2))//D))//3 for x,h in zip(v,raw,strict=True)]
        if (j+1)%31==0:print('step',j+1,'s',round(time.monotonic()-start,1))
        need(time.monotonic()-start<180,'time budget')
    need(min(v)>=0 and len(v)==n+1,'ordinates')
    digest=hashlib.sha256((''.join(str(x)+'\n' for x in v)).encode()).hexdigest()
    print('ORDINATES SHA256 (integers, one per line)',digest)
    # Independent validation of a terminal row and a zero row.
    need(raw is not None and all(x<=y for x,y in zip(v,v[1:])),'monotone')
    w=[]
    for x,y in zip(v,v[1:]):w.extend((3*x,2*x+y,x+2*y))
    w.append(3*v[-1])
    W=3*U
    N=3*n
    q=den(N,W)
    h=six_integrals(w)
    need(h[-1]==0 and h[0]==2*sum(x*x+x*y+y*y for x,y in zip(w,w[1:])),'endpoints')
    g=[x*(q//W)+d2*y for x,y in zip(w,h,strict=True)]
    floor=18*max(g)
    flat=0
    for i in range(n):
        y=g[3*i:3*i+4]
        floor=min(floor,*(sum(v*z for v,z in zip(row,y)) for row in inv))
        flat+=int(len(set(y))==1)
    gamma=Q(floor,18*q)
    M=a+Q(sum(x+y for x,y in zip(v,v[1:])),2*n*U)/a
    cost=M**2/gamma
    end=Q(g[-1],q)
    need(gamma==Q(25731494352819163464504751928117,25731494374906920960000000000000),'gamma')
    need(M==Q(534194097227141601,342208839680000000),'mass')
    need(cost==Q(2568270001610887325336267108143588809,1053962008691472935506114638975672320),'cost')
    need(0<cost<Q(15610178217,10**10)**2,'upper')
    need(end==Q(49999999999999,50000000000000) and flat==5249 and Q(flat,n)<a*M/(2*end),'flat cells')
    print('FLOOR',gamma,'MASS',M,'flat',flat)
    print('UPPER PASS squared',cost,'< (15610178217/10^10)^2')
if __name__=='__main__':certify(sys.argv[1])
