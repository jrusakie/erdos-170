"""Generate a supplementary witness with guard digits. No certificate tests live here."""
import json
from pathlib import Path
import sys
sys.path.insert(0, "code/refaudit")
from hpsolve import arb, ctx, dec, frac, solve


def generate():
    ctx.prec = 720
    n, digits = 28, 90
    extra = ((-1, 8), (2, -8))
    b0, b = frac("0.160197160517"), frac("0.160197160518")
    *_, g0, _ = solve(b0, n, extra, digits, verbose=False, want_p=False)
    for i in range(8):
        *_, g, _ = solve(b, n, extra, digits, verbose=False, want_p=False)
        print("secant", i, dec(arb(b), 68), g.str(8), flush=True)
        if abs(g) < arb("1e-66"):
            break
        if (g - g0).contains(0):
            raise ArithmeticError("singular secant")
        b2 = arb(b) - g * (arb(b) - arb(b0)) / (g - g0)
        b0, g0, b = b, g, frac(dec(b2, 68))
    else:
        raise ArithmeticError("secant iteration did not converge")
    s, a, h, w, p, g, _ = solve(b, n, extra, digits, verbose=True, want_p=True)
    if not abs(g) < arb("1e-66"):
        raise ArithmeticError("final residual")
    def rounded(x):
        text = dec(x, 70)
        if not abs((x - arb(frac(text))) * arb(10)**70) < arb("0.4999999999"):
            raise ArithmeticError("coefficient near rounding midpoint")
        return text
    def coeff(f):
        return [[rounded(c) for c in (q.coeffs() + [arb(0)]*n)[:n]] for q in f.f]
    result = dict(b=dec(arb(b), 68), a=rounded(a), n=n, extra=list(extra),
                  breaks=[[str(q.p), str(q.q)] for q in s.P],
                  note="local variable z=(x-c)/r on [P_i,P_{i+1}], monomial coefficients; approximants, see certify.py",
                  h=coeff(h), w=coeff(w), p=coeff(p))
    Path("data/refaudit/approx.json").write_text(json.dumps(result, indent=0))


if __name__ == "__main__":
    generate()
