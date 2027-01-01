#!/usr/bin/env python3
"""Find again the vector of Ruler170/Witness.lean and check it with exact integers.

usage: python3 review/seeds/witness.py

The vector gives the numerical upper bound behind `Erdos170.erdos170.existing_bounds`,
the third declaration of the pinned Formal Conjectures file. The two main theorems do
not use it. Lean checks the vector itself. This program repeats the search and the check.
"""
from fractions import Fraction
from pathlib import Path
import re
import sys

SIZE, SCALE = 256, 100000
ATOM, TARGET = 62660 * SIZE, SIZE * SCALE**2


def pack(v):
    return sum(x << (64 * i) for i, x in enumerate(v))


def correlations(v):
    product = (pack(v) * pack(reversed(v))) >> (64 * (SIZE - 1))
    return [(product >> (64 * i)) % (1 << 64) for i in range(SIZE + 1)]


def propose():
    """A fixed number of damped steps, in integers. Only a way to find the vector."""
    v = [SCALE] * SIZE
    for _ in range(160):
        c = correlations(v)
        w = [max(0, (TARGET - min(c[i:i + 2]) + ATOM - 1) // ATOM) for i in range(SIZE)]
        larger = list(map(max, v, w))
        if (ATOM + sum(larger))**2 * 10000 < SIZE * TARGET * 24421:
            return larger
        v = [(2 * x + y) // 3 for x, y in zip(v, w)]
    sys.exit('WITNESS FAIL no vector found')


def main():
    v = propose()
    c = [sum(v[i] * v[i + d] for i in range(SIZE - d)) for d in range(SIZE + 1)]
    slack = min(ATOM * v[i] + c[i + e] - TARGET for i in range(SIZE) for e in (0, 1))
    square = Fraction((ATOM + sum(v))**2, SIZE * TARGET)
    if slack < 0 or square >= Fraction(24421, 10000):
        sys.exit('WITNESS FAIL inequalities')
    source = (Path(__file__).resolve().parents[2] / 'lean/Ruler170/Witness.lean').read_text(encoding='utf-8')
    for name, value in (('X', pack(v)), ('atom', ATOM), ('target', TARGET)):
        found = re.findall(rf'^def {name} : ℕ := (0x[\da-f]+|\d+)$', source, re.M)
        if [int(x, 0) for x in found] != [value]:
            sys.exit('WITNESS FAIL the Lean source has another ' + name)
    print('WITNESS PASS', SIZE, 'entries, square of the bound', square, 'below 24421/10000')


if __name__ == '__main__':
    main()
