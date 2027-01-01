#!/usr/bin/env python3
"""Certify a finite word from a previously established enclosure.

These tests implement the sufficient condition in Series.Narrow.cell.
The inputs from the two enclosures are checked by reference.py and
precision.py. This code never decides a digit from a rounded float.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / 'lean' / 'Ruler170'
GUARD = Q(1, 1 << 32)
HALF = Q(1, 2)


def need(p, why):
    if not p:
        raise ValueError(why)


def match(path, field, value):
    src = (LEAN / path).read_text(encoding='utf-8')
    need(re.findall(r'^def '+field+r' : ℝ := ([\d.]+)$', src, re.M)==[value],
         'Lean trial '+field)


def cell(a,b,n,k):
    lo = (1 << n)*a - (k-HALF+GUARD)
    hi = (k+HALF-GUARD) - (1 << n)*b
    return min(lo,hi)


def readout(a,b,length,expected,controls):
    need(0 < a < b and length > 0, 'bracket')
    # Propose each integer by rounding the midpoint, then prove it on both
    # endpoints with the extra 32 bits of error allowed by the theorem.
    def propose(i):
        return ((1<<i)*(a+b)/2+HALF)//1
    integers = [propose(i) for i in range(length+1)]
    margins = [cell(a,b,i,k) for i,k in enumerate(integers)]
    need(min(margins)>Q('0.0005826'), 'guarded rounding cell')
    need(cell(a,b,length+1,propose(length+1))<0, 'first unproved position')
    need(integers[0]==2, 'initial integer')
    word = [v-2*u for u,v in zip(integers,integers[1:])]
    need(all(d in (-1,0,1) for d in word), 'digit range')
    need(sum(d*(1<<(length-1-j)) for j,d in enumerate(word))+(2<<length)
         == integers[-1], 'telescoping')
    value = Q(integers[-1],1<<length)
    need(max(abs(a-value),abs(b-value)) < (HALF+GUARD)/(1<<length), 'tail')
    signs = ''.join('-0+'[d+1] for d in word)
    need(signs.startswith(expected), 'overlap of the two words')
    if controls:
        need(cell(a,b,1,integers[1]+1)<0 and cell(a,b,length,integers[-1]-1)<0,
             'mutated rounding accepted')
        # A midpoint on a half-integer may not be used to assign a digit.
        need(cell(HALF,HALF,0,0)<0 and cell(HALF,HALF,0,1)<0, 'tie accepted')
        # Even with no tie, the guard matters.
        need(cell(HALF-GUARD/2,HALF-GUARD/2,0,0)<0, 'guard omitted')
        print('REJECTED two wrong integers, tie and unguarded comparison',length)
    print('Guarded prefix',length,'least margin > 0.0005826 at',margins.index(min(margins)))
    print('Word',signs)
    print('Word SHA256',sha256(signs.encode('ascii')).hexdigest())
    print('Numerator',integers[-1],'over 2^'+str(length))
    return signs


def certify(M,T,A,B,controls=False):
    for field,v in [('mass100',M),('square100',T),('atom50',A),('boundary50',B)]:
        match('Hundred.lean',field,v)
    lean = (LEAN/'Expansion.lean').read_text(encoding='utf-8')
    need('⌊(2:ℝ)^n * algorithm h (n+32) + 1/2⌋' in lean and
         'code h (n+1) - 2*code h n' in lean and
         '1 / 4294967296' in lean and '2147483649 / 4294967296' in lean,
         'Lean guard or digit convention')
    centre='1.5610178211032992034381358678503554035819193'
    match('Centre.lean','printed',centre)
    lo,hi=Q(centre)-Q('3.2e-43'),Q(centre)+Q('3.2e-43')
    need(lo < Q(M) < Q(M)+Q('1e-100') < hi,'nested intervals')
    coarse = readout(lo,hi,138,'-00+0000-0+000-+',controls)
    readout(Q(M),Q(M)+Q('1e-100'),331,coarse,controls)
    print('SIGNED PREFIX PASS 138 and 331 places',flush=True)
