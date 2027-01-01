#!/usr/bin/env python3
"""Appendix K.  Integer ruler bound and six Fourier modes, stdlib only.

The first check reads the single hexadecimal numeral distributed in Witness.lean.
It does ordinary finite convolutions, independent of the packing argument in Lean.
The second never reads that vector or uses any digits of the proposed constant.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import re


def require(test, reason):
    if not test:
        raise ValueError(reason)


def vector():
    text = (Path(__file__).resolve().parents[1] / "lean" / "Ruler170" / "Witness.lean").read_text()
    tokens = re.findall(r"^def X : ℕ := (0x[0-9a-fA-F]+)$", text, re.M)
    require(len(tokens) == 1, "one hexadecimal numeral")
    number = int(tokens[0], 16)
    require(number.bit_length() <= 256 * 64, "length")
    return [(number >> (64 * j)) % (1 << 64) for j in range(256)]


def corr(v):
    return [sum(x*y for x, y in zip(v, v[k:])) for k in range(len(v) + 1)]


def step(v):
    require(len(v) == 256 and min(v) >= 0 and sum(v) == 23964404, "mass")
    r, a = corr(v), 16040960
    gap = min(r[i+e] + a*v[i] - 256*100000**2 for i in range(256) for e in (0, 1))
    require(gap >= 0, "cell inequality")
    m = Q(a + sum(v), 256*100000)
    require(m*m == Q(100026821798281, 40960000000000) < Q("2.4421"), "cost")
    print("CIRCLE STEP PASS, 512 sides, minimum slack", gap, "squared mass", m*m)


def diff_lt(p, q, t):
    """Prove sqrt(p)-sqrt(q)<t by squaring only nonnegative quantities."""
    require(p >= 0 and q > 0, "square root domain")
    if t >= 0:
        d = p - q - t*t
        return d < 0 or d*d < 4*q*t*t
    d = q - p - t*t
    return d > 0 and d*d > 4*p*t*t


def harmonics(lower, upper):
    # h[j+1] = -(j*u*h[j] + (j-1)*h[j-1])/(j+1), by the sine recurrence.
    h = [(Q(2), Q(2)), (-upper, -lower)]
    for j in range(1, 6):
        vals = [-(j*u*y + (j-1)*x)/(j+1)
                for x in h[-2] for y in h[-1] for u in (lower, upper)]
        h.append((min(vals), max(vals)))
    return h


def six(poly):
    # Use only 3.14 < pi < 3.1416.
    d = Q("0.22")
    require(3*Q("3.14")/2 - Q("4.49") == d and
            1 - d**2/2 + d**4/24 < Q("4.49") * (d - d**3/6), "sign at 4.49")
    lo, hi, eps = Q(".4344"), Q(".435"), Q(".0077")
    require(Q(4, 9)*(1 - (3*Q("3.1416")/2 - Q("4.5"))**2/2) > lo and
            4 < hi**2*(1 + Q("4.49")**2), "sinc range")
    h = harmonics(lo, hi)
    cap = [None, None, *map(Q, (".09462", ".11768", "-.08541", "-.04059", ".07197"))]
    t = [Q(x, 1000) for x in (902, -577, 71, 91, -67, -31, 90)]
    require(diff_lt(2+lo, lo, t[0]) and diff_lt(eps, lo+eps, t[1]), "modes 0/1")
    for k in range(2, 7):
        a = lo - (k*k-1)*eps
        require(a > 0 and h[k][1] <= cap[k], "sinc cap %d" % k)
        s = a if cap[k] > 0 else hi + eps
        require(diff_lt(s+cap[k], s, t[k]), "mode %d" % k)
    require(len(poly) == 7 and min(poly) >= 0, "test polynomial")
    r = corr(poly)
    bound = r[0]*t[0] + 2*sum(r[i]*t[i] for i in range(1, 7))
    require(bound < 0, "moment obstruction")
    require(bound == Q("-0.160"), "printed bound")
    print("CIRCLE SIX PASS, moment upper bound", bound)


def reject(call, reason):
    try:
        call()
    except ValueError as exc:
        require(str(exc) == reason, "unexpected cause")
        print("CIRCLE REJECTED", reason)
        return
    raise ValueError("missed mutation " + reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    v = vector()
    step(v)
    six([1, 2, 3, 3, 3, 2, 1])
    if args.controls:
        reject(lambda: step(v[:-1] + [v[-1]+1]), "mass")
        reject(lambda: step([v[0]+v[-1], *v[1:-1], 0]), "cell inequality")
        reject(lambda: six([1, 0, 0, 0, 0, 0, 0]), "moment obstruction")
        for a, b in ((4, 1), (1, 4), (0, 4), (1, 1)):
            c = {0: 0, 1: 1, 4: 2}
            for offset in (-1, 0, 1):
                require(diff_lt(Q(a), Q(b), (c[a]-c[b])+Q(offset, 10)) == (offset > 0),
                        "strict comparison")
        print("CIRCLE CONTROLS PASS, 3 mutations and 12 endpoint comparisons")


if __name__ == "__main__":
    main()
