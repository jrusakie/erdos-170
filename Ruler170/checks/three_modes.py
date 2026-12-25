"""A signed convolution-square interpretation of (4.4) fails as well.

Rational integration of Taylor polynomials, with Lagrange remainders.
The argument in the article uses only three frequencies. This optional
calculation is independent of every Lean proof of the limit.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re
from witness import m, U, A, require

q,r = Q(44934094,10**7),Q(44934095,10**7)
a = Q(A,m*U)
degree = 64
def sine(x):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(degree//2))
def cosine(x):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(degree//2))
def err(x):
    return x**degree/factorial(degree)
def read_vector():
    text=(Path(__file__).resolve().parents[1]/'Ruler170/Witness.lean').read_text(encoding="utf-8")
    x,=re.findall(r'^def X : ℕ := (0x[\da-f]+)$',text,re.M)
    return [(int(x,16) >> (64*i)) % (1<<64) for i in range(m)]
def prove(v):
    require(len(v)==m and min(v)>=0 and sum(v)==23964404,'profile')
    require(q*cosine(q)-sine(q)<-(q+1)*err(q),'critical point on right')
    require(r*cosine(r)-sine(r)>(r+1)*err(r),'critical point on left')
    M=a+Q(sum(v),m*U)
    Z=M*M-2
    require(0<M-Q(9,10) and Q(9,10)<2*a and (M-Q(9,10))**2<Z<M*M,'defect mass < 0.9')
    moments=[Q(sum(w*((i+1)**d-i**d) for i,w in enumerate(v)),m**d*U*d)
             for d in range(1,degree,2)]
    require(moments[0]==M-a,'mass')
    for k,L,H,R in [(1,17,18,659),(2,714,715,640),(3,728,729,640)]:
        x=k*q
        # The real part integrates cos(kθs). Its θ derivative has modulus at most k(M-a).
        center=a+sum((-1)**j*x**(2*j)*moment/factorial(2*j)
                     for j,moment in enumerate(moments))
        radius=(M-a)*(err(x)+k*(r-q))
        require(Q(L,1000)<center-radius<=center+radius<Q(H,1000),'mode '+str(k))
        # The transform of the reference measure is 2 sinc, a 1-Lipschitz function.
        upper=2*(sine(x)+err(x))/x+k*(r-q)
        require(Q(L,1000)**2-upper>Q(R,1000)**2,'square root '+str(k))
        print(f'{L}/1000 < Re P({k}) < {H}/1000, |root({k})| > {R}/1000')
    W=Q(9,10)
    require(min(714+640,728+640)>1000*W,'signs at k=2,3')
    u2,u3=Q(75,1000),Q(89,1000)
    # Real integrals of 2(cos(t)-3/4)^2 and |1+2z+2z^2+z^3|^2.
    negative=u2-3*Q(17+659,1000)+Q(17,8)*W
    positive=10*W+16*Q(18-659,1000)+8*u2+2*u3
    require(negative<0 and positive<0,'both signs')
    print('THREE MODES PASS. Upper bounds with negative and positive sign:',negative,positive)
if __name__=='__main__':
    prove(read_vector())
