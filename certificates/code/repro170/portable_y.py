"""Generate a rational Chebyshev candidate from the reference, leaving certification to ycert."""
from pathlib import Path
from fractions import Fraction
import sys, json
sys.path.insert(0, "code/ref2")
import ysolve as y
from flint import fmpq, arb, ctx
import numpy as np


def generate():
    ref = y.Ref()
    ctx.prec = 600
    n = 28
    pieces = list(ref.h.P)
    rhs, _, _ = y.rhs_pw(ref)
    matrix, _ = y.build_matrix(ref, pieces, n, y.Hd(ref.h))
    nodes = [(arb.pi() * (2*k+1) / (2*n)).cos() for k in reversed(range(n))]
    points = [arb((l+r)/2) + arb((r-l)/2)*z for l,r in zip(pieces,pieces[1:]) for z in nodes]
    def solved(F, sign=1):
        a = np.array([sign*float(y.at(F, x).mid()) for x in points])
        return np.linalg.solve(matrix, a)
    c = [Fraction(float(t)) for t in solved(rhs)]
    def as_polys(values):
        q = [fmpq(t.numerator,t.denominator) for t in values]
        return [q[j:j+n] for j in range(0,len(q),n)]
    for i in range(10):
        poly = y.cheb_to_pw(pieces,as_polys(c))
        residual = y.residual_pw(ref,poly,rhs)
        corrections = [Fraction(float(t)) for t in solved(residual,-1)]
        m = max(map(abs,corrections))
        print("correction", i, float(m), flush=True)
        if m < Fraction(1,10**87):
            break
        c = [a+b for a,b in zip(c,corrections)]
    else:
        raise ArithmeticError("Y refinement did not converge")
    scale=10**62
    rounded=[Fraction(round(x*scale),scale) for x in c]
    if min(Fraction(1,2)-abs((x-y0)*scale) for x,y0 in zip(c,rounded)) <= Fraction(1,10**10):
        raise ArithmeticError("Y coefficient too close to a rounding midpoint")
    def show(q):
        return f"{q.p}/{q.q}"
    result = dict(README="Rational Chebyshev coefficients for the response on [b,1]. Check with ycert.py.",
                  n=n, P=list(map(show,pieces)),coef=[list(map(show,d)) for d in as_polys(rounded)])
    Path("data/ref2/Ytilde.json").write_text(json.dumps(result,sort_keys=True,indent=1)+"\n")


if __name__ == "__main__":
    generate()
