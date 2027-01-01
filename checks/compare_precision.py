#!/usr/bin/env python3
"""Compare two checked 100-place trials on the same rational partition.

The second input is untrusted. Both go through all of precision.py. This
additional calculation measures the change in the *corrected* mass in
Appendix M. It gives no license to replace the fixed data in an archive.

Write R = u G + corr(G,G) - 1 and T = (u + S_G^T) Q - 1, with
S_G D = corr(G,D) + corr(D,G), on the common interval I. For
G' = G + D, Q' = Q + H, L = u + S_G and B = corr(D,D),

    R' - R = L D + B + (u' - u) G',
    <Q, L D> = integral(D) + <T,D>.

The program checks both identities by exact polynomial arithmetic. Insert
them in m_c = u + integral(G) - <Q,R>. The resulting five terms are
listed in compare(). Since |I| <= 1, the uniform norm of S_G D is at
most 2 ||G|| ||D||. Integration of |B| over I is bounded by half the
square of the L1 norm of D, by symmetry and Fubini.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import precision as p
from precision import r, Q, P, dec, need, S


def difference(f, g):
    return [(u, v, x-y) for u, v, (x, y) in r.refine(f[0][0], S, f, g)]


def local_bound(field, left, right):
    """Chebyshev one-norm from the local integers by Horner recurrence.

    This route avoids both the change to global coordinates and the
    binomial expansion used by reference.cheb. The scale doubles at each
    step, using 2x T_0 = 2 T_1 and 2x T_j = T_(j-1) + T_(j+1) for j > 0.
    """
    top = Q(0)
    for a, b in zip(left[field], right[field], strict=True):
        row = [y-x for x, y in zip(a, b, strict=True)]
        values, scale = [row[-1]], 1
        for c in reversed(row[:-1]):
            scale *= 2
            out = [0] * (len(values)+1)
            out[0] = scale*c
            out[1] = 2*values[0]
            for j, v in enumerate(values[1:], 1):
                out[j-1] += v
                out[j+1] += v
            values = out
        top = max(top, Q(sum(map(abs, values)), scale*S))
    return top


def examine(path):
    raw = path.read_bytes()
    p.verify(path, first=False, controls=True)
    u, b, g, q = p.parse(path)
    need(path.read_bytes() == raw, 'trial changed during inspection')
    first = int(S*b)
    f = r.corr(g, g, first, S)
    residual = [(i, j, u*x+y-1) for i, j, (x, y) in r.refine(first, S, g, f)]
    rev = P([0, -1])
    even = [(-j, -i, z(rev)) for i, j, z in reversed(q)] + q
    a = r.corr(even, g, first, S)
    adjoint = [(i, j, u*x+y-1) for i, j, (x, y) in r.refine(first, S, q, a)]
    need(max(r.cheb(residual), r.cheb(adjoint)) <= p.E, 'residual bound')
    m = u + r.integral(g) - r.inner(q, residual)
    need(abs(m-dec(p.M+'372')) <= dec('1e-104'), 'corrected mass')
    print('Trial SHA-256', hashlib.sha256(raw).hexdigest())
    return json.loads(raw), u, g, q, residual, adjoint, m


def compare(left, right):
    x, u, g, q, res, adj, m = examine(left)
    y, v, gp, qp, res_p, _, mp = examine(right)
    need(x['knots'] == y['knots'], 'a common partition is required for this comparison')
    start = x['knots'][0]
    D, H = difference(gp, g), difference(qp, q)
    d, h = local_bound('h', x, y), local_bound('w', x, y)
    need(d == r.cheb(D) and h == r.cheb(H), 'Chebyshev norm disagreement')
    GD = r.corr(g, D, start, S)
    DG = r.corr(D, g, start, S)
    LD = [(i, j, u*z+s+t) for i, j, (z, s, t) in r.refine(start, S, D, GD, DG)]
    B = r.corr(D, D, start, S)
    for i, j, (a, b, l, w, z) in r.refine(start, S, res_p, res, LD, B, gp):
        need((a-b-l-w-(v-u)*z).is_zero(), ('residual expansion', i, j))
    need(r.inner(q, LD) == r.integral(D)+r.inner(adj, D), 'transposition')
    terms = [(v-u)*(1-r.inner(qp, gp)), -r.inner(D, adj), -r.inner(H, res),
             -r.inner(H, LD), -r.inner(qp, B)]
    bounds = [abs(v-u)*p.E, d*r.cheb(adj), h*r.cheb(res),
              h*d*(abs(u)+2*r.cheb(g)), r.cheb(qp)*d*d/2]
    need(sum(terms, Q(0)) == mp-m, 'corrected mass identity')
    need(all(abs(a) <= b for a, b in zip(terms, bounds, strict=True)), 'term bounds')
    cap = sum(bounds, Q(0))
    need(abs(mp-m) <= cap, 'perturbation bound')

    # Apply the error estimate in Appendix M separately to both trials.
    radius = 46000000*p.E**2
    lo, hi = min(m, mp)-radius, max(m, mp)+radius
    need(dec(p.M) < lo < hi < dec(p.M)+dec('1e-100'), 'mass prefix')
    need(dec(p.T) < lo**2 < hi**2 < dec(p.T)+dec('1e-100'), 'square prefix')
    print('Uniform bounds on the trial changes', r.say(d, 12), r.say(h, 12))
    print('Corrected mass difference <=', r.say(abs(mp-m), 12))
    print('Sum of the five upper bounds <=', r.say(cap, 12))
    print('TRIAL COMPARISON PASS common partition, exact identities, both 100-place prefixes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trial', type=Path, help='second trial in the format of checks/make_precision.py')
    try:
        compare(p.BASE, parser.parse_args().trial)
    except (ValueError, TypeError, ArithmeticError, OSError) as exc:
        sys.exit('TRIAL COMPARISON FAIL '+str(exc))
