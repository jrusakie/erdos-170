"""Independent finite arithmetic for the optional threshold in Section 6.

It does not approximate the answer series. Integers only, no dependencies.
"""
from fractions import Fraction

v, U, A = 256, 100000, 16040960
B = v * U**2

def correlations(w):
    return [sum(x*y for x,y in zip(w, w[d:])) for d in range(v+1)]

def update(w):
    c = correlations(w)
    return [max(0,(B - min(c[i], c[i+1]) + A - 1)//A) for i in range(v)]

def checked(flag):
    if not flag:
        raise ArithmeticError('threshold certificate mismatch')

def run():
    w = [U] * v
    for _ in range(37):
        w = [(2*x+y)//3 for x,y in zip(w,update(w))]
    w = list(map(max,w,update(w)))
    checked(len(w)==v and min(w)>=0 and sum(w)==23964404)
    c = correlations(w)
    slack = [c[i+e] + A*x - B for i,x in enumerate(w) for e in (0,1)]
    checked(len(slack)==512 and min(slack)==1585624)
    mass = Fraction(A+sum(w), v*U)
    checked(mass == Fraction(10001341,6400000))
    checked(mass**2 == Fraction(100026821798281,40960000000000) < Fraction(24421,10000))
    print('PROFILE PASS',len(slack),'strict tests, min slack',min(slack),'mass',mass,'square',mass**2)
    # The last right-hand score has an empty sum. Erasing w[-1] must fail.
    bad = w[:-1]+[0]
    checked(correlations(bad)[v] + A*bad[-1] - B == -B and slack[-1] == 8888320)
    print('ENDPOINT rejected 255 1 slack',-B)

if __name__ == '__main__':
    run()
