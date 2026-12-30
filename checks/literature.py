#!/usr/bin/env python3
"""Check units, ordering, one-sided rounding and the comparison with C_1c.

This checks the numerical implications of the source statements in PRIOR-WORK.md.
It does not try to validate the cited authors' proofs.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from enclosures import parse, need

ANON = Q(2568270001610887325336267108143588809, 1053962008691472935506114638975672320)
MARTINI = Q(1926202501526875772396614122088415307, 790471507028037119704636280245583872)
GARMAN = Q(1559537252199946255651135943121, 640000000000000000000000000000)
DU = 410378195722515456620959705443425185743805


def leech():
    # The derivative numerator of sinc is x cos x - sin x. It increases
    # strictly on (pi, 3 pi/2). Taylor with Lagrange remainders for both.
    def sign(x):
        c = sum((-1)**j * x**(2*j) / factorial(2*j) for j in range(22))
        s = sum((-1)**j * x**(2*j+1) / factorial(2*j+1) for j in range(22))
        d = x*c-s
        err = x**44 / factorial(43) + x**44 / factorial(44)
        need(abs(d) > err, 'Taylor sign')
        return 1 if d > 0 else -1
    a, b = Q('4.49340945790906417'), Q('4.49340945790906418')
    need(sign(a) < 0 < sign(b), 'root bracket')
    # K_0 = 2 + 2/sqrt(1+theta^2) at tan theta = theta.
    l = Q('2.43446725642244')
    h = l + Q('1e-14')
    need((l-2)**2 * (1+b*b) < 4 < (h-2)**2 * (1+a*a), 'Leech endpoints')
    return l, h


def one_sided(x, decimal):
    q = Q(decimal)
    need(q - Q(1, 10**len(decimal.split('.')[1])) < x <= q, 'rounding '+decimal)


def compare(bounds, paper):
    (mass_lo, mass_hi), (lo, hi), *_ = bounds
    l, h = leech()
    need(2 < Q('2.4344672') < l < h < Q('2.4344673'), 'Leech prefix')
    l, h = l+Q(1,20000), h+Q(1,20000)
    need(Q('2.4345172') < l < h < Q('2.4345173'), 'anonymous prefix')
    need(Q('1.5602939647')**2 < l < h < ANON < Q('1.5610178217')**2, 'Theorem 7.1')
    ordered = [h, Q(24347,10000), Q('2.43471'), Q(24361,10000), Q(12181,5000),
               Q(1949,800), lo, hi, Q('2.436776637802093'), Q('2.436776637849819'),
               MARTINI, ANON, GARMAN, Q(24374156320573504,10**16), Q('2.648747012'), Q(3)]
    need(all(x < y for x,y in zip(ordered, ordered[1:])), 'squared costs')
    for x, dec in ((GARMAN, '2.4367769565624161'), (ANON, '2.436776639415567'),
                   (MARTINI, '2.436776638248336')):
        one_sided(x, dec)
    need(hi < Q('2.4421') and Q('2.434928041864') < lo, 'different problems')
    for a,b in [(mass_lo**2, mass_hi**2), (lo,hi)]:
        need(DU*b < 10**42 < (DU+1)*a, 'C_1c comparison')
    rows = paper.split(r'\begin{tabular}{@{}llll@{}}')
    need(len(rows) == 2, 'bounds table')
    tex = rows[1].split(r'\end{tabular}')[0]
    for token in ('2.4344672', '2.4345172', '2.43470', '2.43471', '2.4361', '2.4362',
                  '2.43625', '3', '2.648747012', '2.4374156320573504',
                  '2.4367769565624161', '2.436776639415567', '2.436776638248336',
                  '2.436776637849819', '2.436776637802093'):
        tail = r'\ldots' if token in ('2.4344672','2.4345172') else ''
        need(tex.count('$'+token+tail+'$') == 1, 'paper bound '+token)
    need(paper.count('0.'+str(DU)) == 1, 'Du numerator')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('log100',type=Path)
    opt = parser.parse_args()
    bounds = parse(opt.log100.read_text(),100)
    paper = (HERE.parent/'paper'/'sections'/'01-introduction.tex').read_text(encoding='ascii')
    compare(bounds, paper)
    for old,bad,reason in (
            ('2.436776638248336','2.436776638248335','paper bound 2.436776638248336'),
            (str(DU),str(DU+1),'Du numerator')):
        try:
            compare(bounds,paper.replace(old,bad))
        except ValueError as exc:
            if str(exc) != reason:
                raise
            print('REJECT',reason)
        else:
            raise ValueError('mutation accepted')
    print('COMPARISON PASS 15 bounds on c^2, 42 places of 1/m_*^2, 2 controls')


if __name__ == '__main__':
    main()
