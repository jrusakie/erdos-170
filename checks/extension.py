#!/usr/bin/env python3
"""Regenerate the optional extension candidate, never the proof of its bounds.

In the paper route, only the candidate knots and dyadic polynomial
coefficients are supplied. The independent proof is in propagation.py.
Use --print-candidate to emit JSON on stdout instead of comparing.
"""
import argparse
import json
import os
from pathlib import Path
import sys
from flint import ctx

HERE = Path(__file__).resolve().parent
CERT = HERE.parent/'certificates'


def generate():
    paths, start, prec = sys.path[:], Path.cwd(), ctx.prec
    try:
        ctx.prec = 500
        os.chdir(CERT)
        sys.path.insert(0,str(CERT/'code/refaudit'))
        import wext
        W = wext.extend(wext.load(HERE/'candidates/fixed/refaudit/approx.json'),5,16,24,verbose=False)[0]
        def terms(q):
            if not q.is_finite() or not q.is_exact():
                raise ArithmeticError('not a dyadic number')
            return [int(i) for i in q.man_exp()]
        return {'knots': [str(x) for x in W.P],
                'coefficients': [[terms(t) for t in f.coeffs()] for f in W.f]}
    finally:
        ctx.prec = prec
        os.chdir(start)
        sys.path[:] = paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--print-candidate',action='store_true')
    opt = parser.parse_args()
    data = json.dumps(generate(),sort_keys=True,indent=1)+'\n'
    if opt.print_candidate:
        sys.stdout.write(data)
    elif data.encode('ascii') != HERE.joinpath('extension.json').read_bytes():
        raise ValueError('extension candidate differs from the archived one')
    else:
        print('EXTENSION CANDIDATE PASS, knots and dyadic coefficients match exactly')


if __name__ == '__main__':
    main()
