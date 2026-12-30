#!/usr/bin/env python3
"""Optional search for the 100-place witness. The independent proof uses precision.py.

The last few integer coefficients may vary with BLAS. The verification
criteria do not depend on bit-for-bit reproducibility of the search.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
EXP = 75
S = 10**EXP


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new candidate JSON, outside the distribution')
    path = parser.parse_args().output.resolve()
    if path == ROOT or ROOT in path.parents or path.exists():
        parser.error('use a new path outside the distribution')
    spec = importlib.util.spec_from_file_location('search170', ROOT/'constant.py')
    c = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(c)
    degree, order, c.ctx.prec = c.parameters(100)
    a, b, h, w, _ = c.solve(100, degree, order, log=lambda s: print(s, flush=True))
    if len(h.P) != 22 or h.P != w.P or h.P[0] != b or h.P[-1] != 1:
        sys.exit('unexpected trial partition')

    def at_scale(q):
        n = int(q*S)
        if c.fmpq(n, S) != q:
            sys.exit('inexact scale')
        return n

    def lattice(x):
        return at_scale(c.decimal_fraction(x, EXP))

    def local(field):
        return [[lattice(poly[i]) for i in range(degree+1)] for poly in field.f]

    witness = {'a':lattice(a), 'knots':[at_scale(x) for x in h.P], 'scale':EXP,
               'h':local(h), 'w':local(w)}
    payload = (json.dumps(witness,sort_keys=True,separators=(',',':'))+'\n').encode('ascii')
    with path.open('xb') as out:
        out.write(payload)
    print(f'{len(payload)} bytes of trial coefficients written, not verified')


if __name__ == '__main__':
    main()
