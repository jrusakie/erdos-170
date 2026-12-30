#!/usr/bin/env python3
"""Check positive and negative constant.py transcripts with exact rationals.

This is an output consistency check, not an independent proof of the analytic
estimates.  It needs only the Python standard library. Run from the repo root:
  python3 checks/enclosures.py LOG40 LOG100 LOGCONTROLS --paper paper/sections
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import re
import sys

KEYS = ('m_*', 'm_*^2', 'a_*', 'b')
PREFIX = ('1.5610178211032992034381358678503554035819193116616322848211588752847767704832974733100177208633419958',
          '2.4367766378020918359347398468983648734513196693862175510555666044646892105613646494239398369853095452',
          '0.62660077361009238625512363220770380079579977094593',
          '0.16019716051723549163002297770994088699587684208436')
CLAIM, RADIUS = '1.5610178211032992034381358678503554035819193', '3.2e-43'
WIDTH = ('1.98e-117', '6.16e-117', '7.80e-59', '1.42e-58')
NUM = r'\d+\.\d+'
FAILURES = {
    'coefficient': r'proved, but only with width \d+\.\d+e-21 > 1e-40',
    'coarse': r'step 2: no ball is mapped into itself \(residual too large\)',
    'boundary': r'proved, but only with width \d+\.\d+e-14 > 1e-40',
    'kernel': r'step 1: the candidate does not solve the equations',
    'radius': r'the claim \|m_\* - M\| <= R is not proved',
    'centre': r'the claim \|m_\* - M\| <= R is not proved',
}


def need(cond, message):
    if not cond:
        raise ValueError(message)


def parse(text, digits):
    lines = text.splitlines()
    need(lines and lines[0].startswith('python-flint 0.9.0, numpy 2.5.5;'), 'versions')
    need(lines.count('PROVED:') == 1 and 'REFUSED' not in text, 'verdict')
    i = lines.index('PROVED:')
    records = lines[i+1:]
    need(len(records) == 10 and re.fullmatch(r'processor time \d+\.\d+ s', records[-1]),
         'incomplete transcript')
    need(records[-2].strip() == f'claim |m_* - {CLAIM}| <= {RADIUS}: proved', 'claim text')
    need([x[:2].strip() for x in lines[:i] if re.match(r'^ [1-8]\. ', x)] == list('12345678'),
         'missing proof step')
    bounds = []
    for j, key in enumerate(KEYS):
        a = re.fullmatch(r' ' + re.escape(key) + r' +>= (' + NUM + ')', records[2*j])
        b = re.fullmatch(r' ' + re.escape(key) + r' +<= (' + NUM + r') +\(width <= (\d+\.\d+e-\d+)\)',
                         records[2*j+1])
        need(a and b, 'interval syntax ' + key)
        left, right, width = F(a[1]), F(b[1]), F(b[2])
        need(0 < left < right and right-left <= width, 'width ' + key)
        count = (100 if j < 2 else 50) if digits == 100 else (40 if j < 2 else 20)
        start = F(PREFIX[j][:2+count])
        need(start < left and right < start+F(1,10**count), 'decimal prefix ' + key)
        if digits == 100:
            need(width <= F(WIDTH[j]), 'published width ' + key)
        bounds.append((left, right))
    (l, h), (lo, hi), (a, A), (b, B) = bounds
    need(h-l <= F(1, 10**digits), 'target precision')
    need(F(CLAIM)-F(RADIUS) < l <= h < F(CLAIM)+F(RADIUS), 'claim containment')
    need(l*l <= hi and lo <= h*h, 'inconsistent square')
    need(F('0.6096') < a <= A < F('0.6436') and F('0.160103') < b <= B < F('0.160297'),
         'outside window')
    need(1-2*b < 2*a*a, 'profile margin')
    need(hi < F('2.43677664') and lo > F('2.434928041864'), 'threshold comparison')
    need(hi < F('2.43677663824833546'), 'earlier upper bound')
    if digits == 100:
        # Even squaring the outward printed mass interval yields the same 100-digit prefix.
        need(F(PREFIX[1]) < l*l < h*h < F(PREFIX[1])+F(1,10**100), 'squared prefix')
        need(F('1.561017821103') < l and h < F('1.561017821103') + F('3e-13'), 'short mass')
        need(F('2.436776637802') < lo and hi < F('2.436776637802') + F('9.2e-14'), 'short square')
    return bounds


def controls(text):
    lines = text.splitlines()
    need(len(lines) == 14 and lines[1] == 'unchanged candidate: accepted', 'positive control')
    for j, (name, reason) in enumerate(FAILURES.items()):
        need(lines[2+2*j].startswith('refused as required  '+name+': '), 'control name '+name)
        need(re.fullmatch('    reason: '+reason, lines[3+2*j]), 'control reason '+name)


def front_page(text):
    # The second centred line in the cover box repeats the variable c.
    line = 'c=' + CLAIM + r'+\varepsilon'
    need(sum(row.strip() == line for row in text.splitlines()) == 1, 'front centre')
    need(text.count(r'$|\varepsilon|<3.2\cdot10^{-43}$')==1,'front radius')
    need(text.count('$c^2='+PREFIX[1][:22]+r'\ldots$')==1,'front square')


def paper(folder):
    source = (folder/'11-digits.tex').read_text('ascii')
    part = source.split(r'Let $M_{100}$ and $S_{100}$', 1)[1].split(r'\status', 1)[0]
    part = re.sub(r'\s|\\,|&|\\\\|\\phantom\{1\.\}', '', part)
    need(re.findall(r'[012]\.\d{30,}', part) == list(PREFIX), 'printed decimals')
    front = (folder/'00-front.tex').read_text('ascii')
    front_page(front)
    for token,bad,reason in ((CLAIM, CLAIM[:-1]+'4', 'front centre'),
                             (r'+\varepsilon', r'-\varepsilon', 'front centre'),
                             ('10^{-43}', '10^{-44}', 'front radius'),
                             (PREFIX[1][:22], PREFIX[1][:21]+'4', 'front square')):
        reject(lambda: front_page(front.replace(token,bad)),reason)
    print('FRONT PAGE OK centre, sign, radius, square, 4 mutations')


def reject(f, reason):
    try:
        f()
    except ValueError as exc:
        need(str(exc) == reason, f'unexpected refusal {exc} in place of {reason}')
        print('REJECT', reason)
    else:
        raise ValueError('mutation accepted: '+reason)


def main():
    parser = ArgumentParser(description=__doc__)
    for role in ('quick', 'extended', 'negative'):
        parser.add_argument(role, type=Path)
    parser.add_argument('--paper', type=Path)
    arg = parser.parse_args()
    short, full, neg = (p.read_text('ascii') for p in (arg.quick, arg.extended, arg.negative))
    x, y = parse(short, 40), parse(full, 100)
    for (a, b), (u, v), k in zip(x, y, KEYS):
        need(max(a, u) <= min(b, v), 'disjoint runs '+k)
        print('OK', k, 'overlap and certified decimal intervals')
    controls(neg)
    if arg.paper:
        paper(arg.paper)
        print('OK printed 100/100/50/50 decimal places and title page')
    reject(lambda: parse(full.rsplit('processor time', 1)[0], 100), 'incomplete transcript')
    reject(lambda: parse(full.replace(CLAIM+'|', '1.562|'), 100), 'claim text')
    reject(lambda: parse(re.sub(r'width <= \S+\)', 'width <= 1.00e-999)', full, count=1), 100),
           'width m_*')
    reject(lambda: parse(full.replace(' 3. slope', ' 9. slope'), 100), 'missing proof step')
    reject(lambda: controls(neg.replace('step 1: the candidate', 'unexpected exception: the candidate')),
           'control reason kernel')
    print('ENCLOSURES OK digits=40,100 controls=6 mutations=5 exact-rational comparisons')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, IndexError, OSError) as exc:
        sys.exit('ENCLOSURES FAIL '+str(exc))
