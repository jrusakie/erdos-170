"""Short exact cross-checks. No calculation of a limiting quantity."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re
from witness import A, B, m, require

# Coefficients in p, increasing order. The simplex for two letters is [0,1].
def add(*polys):
    return [sum(a[i] for a in polys if i<len(a)) for i in range(max(map(len,polys)))]
def scale(k,a): return [k*t for t in a]
def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def power(a,n):
    b=[1]
    for _ in range(n): b=multiply(a,b)
    return b
def mean(a): return sum(Q(x,i+1) for i,x in enumerate(a))
def simplex():
    a=[1,-2,2]
    b=[0,1,-1]
    expectation=add([1],scale(-1,power(add([1],scale(-1,a)),4)),
                    scale(-1,power(add([1],scale(-1,b)),4)),power(b,4),
                    scale(6,multiply(power(a,2),power(b,2))))
    # Independently expand the multinomial count, with three ordered classes.
    terms=[]
    for i in range(5):
        for j in range(5-i):
            terms.append(scale(min(i,j)*comb(4,i)*comb(4-i,j),
                         multiply(power(a,i),multiply(power(b,j),power(b,4-i-j)))))
    require(add(*terms)==expectation,'multinomial and inclusion-exclusion differ')
    value=mean(power(expectation,4))/16
    require(value==Q(27426452,3114293325),'wrong simplex moment')
    print('S1^4 =',value,'PASS')
def mutate():
    src=Path(__file__).resolve().parents[1]/'Ruler170/Witness.lean'
    def read(name):
        x,=re.findall(r'^def '+name+r' : ℕ := (0x[0-9a-f]+|[0-9]+)$',
                      src.read_text(encoding='utf-8'),re.M)
        return int(x,0)
    X=read('X')
    require(A==read('atom') and B==read('target') and X.bit_length()<=64*m,'parameters')
    def edge(y):
        return A*((y>>(64*(m-1)))%(1<<64))-B
    # At i=m-1, e=1 the correlation is empty, leaving just A v[m-1].
    require(edge(X)>=0,'original last row')
    erased=X%(1<<(64*(m-1)))
    require(edge(erased)==-B<0 and erased!=X,'erasing the last lane was not detected')
    print('LAST CELL PASS original slack',edge(X),'erased',edge(erased))
if __name__=='__main__':
    simplex()
    mutate()
