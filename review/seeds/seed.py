#!/usr/bin/env python3
"""Compare the executable Lean input with the normalized and expanded rows."""
from fractions import Fraction as Q
from runpy import run_path
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1] / 'lean'
SOURCE = PROJECT / 'Ruler170/ExactInput.lean'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def scaled(x, scale):
    y = Q(x) * 10**scale
    check(y.denominator == 1, 'nonintegral scaled coordinate')
    return y.numerator


def panels(raw):
    a, b = Q(raw['a']), Q(raw['b'])
    knots = [Q(int(x), int(y)) for x, y in raw['breaks']]
    check(len(knots) == 14 and knots[0] == b and knots[-1] == 1, 'endpoints')
    data = []
    area = Q(0)
    for l, r, row in zip(knots[:-1], knots[1:], raw['h'], strict=True):
        check(l < r and len(row) == 28, 'panel size')
        # Empty lists encode the constant 1/a on the two terminal panels.
        z = [] if l >= 1-b else [scaled(x, 55) for x in row]
        mean = (sum((Q(x, (i+1)*10**55) for i, x in enumerate(z) if not i % 2), Q(0))
                if z else 1/a)
        area += (r-l) * mean
        data.append((scaled(l, 45), scaled(r, 45), z))
    return data, a+area


def lean_input(data):
    lines = ['module', '', 'public import Ruler170.ExactPanels', '',
             '/-!', '# Integer input for the executable approximation',
             '', 'Reconstructed by checks/seed.py from the normalized input rows.',
             'The last two empty lists request the exact constant 1/a on the tail.',
             '-/', '', '@[expose] public section', 'namespace Ruler170.Exact.Short',
             '', 'def input : List Panel := [']
    panels_text = []
    for l, r, z in data:
        coeff = (',\n     '.join(map(str, z)))
        panels_text.append(f'  ⟨{l},\n   {r},\n   [{coeff}]⟩')
    lines.extend([',\n'.join(panels_text) + ']', '',
                  'end Ruler170.Exact.Short', ''])
    return '\n'.join(lines)


DIGEST = HERE / 'Seed.sha256'


def auxiliary(raw):
    knots, _ = panels(raw)
    b = Q(raw['b'])
    check(scaled(raw['a'], 55) == 6266007736100923862551236322077038007956727214800062929, 'a on denominator')
    text = ['module', '', 'public import Ruler170.ExactPanels', '',
            '/-!', '# Integer input for the transpose and slope trials', '',
            'Reconstructed by checks/seed.py. The slope is multiplied by',
            'A squared. The two empty lists request the exact plateau.',
            '-/', '', '@[expose] public section', 'namespace Ruler170.Enclose',
            'open Ruler170.Exact.Short', '']
    for src, name in [('w', 'dualData'), ('p', 'slopeData')]:
        text.append(f'def {name} : List Panel := [')
        out = []
        for (l, r, _), row in zip(knots, raw[src], strict=True):
            check(len(row) == 28, 'auxiliary row')
            z = [] if src == 'p' and Q(l, 10**45) >= 1-b else [scaled(x, 55) for x in row]
            coeff = ',\n     '.join(map(str, z))
            out.append(f'  ⟨{l},\n   {r},\n   [{coeff}]⟩')
        text.extend([',\n'.join(out) + ']', ''])
    text.extend(['end Ruler170.Enclose',''])
    return '\n'.join(text)


def fmt(x):
    return f'{x.numerator}/{x.denominator}'


def expanded(data, a):
    """Expand one interval at a time with an affine Horner recurrence."""
    prev = []
    for left, right, z in data:
        if z:
            p = []
            offset, slope = Q(-left-right, right-left), Q(2*10**45, right-left)
            for x in reversed(z):
                p = ([Q(x, 10**55) + offset*p[0]] +
                     [slope*u + offset*v for u, v in zip(p, p[1:])] +
                     [slope*p[-1]] if p else [Q(x, 10**55)])
        else:
            p = [1/a]
        length = max(len(p), len(prev))
        diff = [u-v for u, v in zip(p + [0]*(length-len(p)), prev + [0]*(length-len(prev)))]
        while diff and not diff[-1]:
            diff.pop()
        yield Q(left, 10**45), True, diff
        prev = p
    yield Q(1), False, [-x for x in prev]


def expected(raw, witness):
    data, q = panels(raw)
    a = Q(raw['a'])
    check(lean_input(data).encode() == SOURCE.read_bytes(), 'integer panels')
    check(auxiliary(raw).encode() == (SOURCE.parent / 'EncloseInput.lean').read_bytes(),
          'auxiliary panels')
    run_path(str(HERE / 'lanes.py'))['same'](SOURCE.parent, witness['samples']['proposal'])
    check(a == Q(witness['a']) and Q(raw['b']) == Q(witness['b']), 'reference point')
    check(q == a + Q(witness['integrals']['areaH']['value']), 'normalized area')
    lines = []
    for t in (Q(-2), Q(-1), Q(-1, 2), Q(0), Q(1, 3), Q(1), Q(2)):
        lines.append(f'tent {fmt(t)} {fmt(max(Q(0), 1-abs(t)))}')
    matrix = [[0, 1, 2], [2, 1, 3], [1, 0, 2]]
    inverse = [[-2, 2, -1], [1, 2, -4], [1, -1, 2]]
    for i, row in enumerate(inverse):
        for j, v in enumerate(row):
            check(sum(row[k]*matrix[k][j] for k in range(3)) == 3*(i == j), 'inverse')
            lines.append(f'inverse {i} {j} {fmt(Q(v,3))} {int(i == j)}/1')
    count = 0
    for (x, b, ys), (k, closed, den, nums) in zip(expanded(data, a), witness['h'], strict=True):
        check(Q(k) == x and b is closed, 'jump endpoint')
        check(ys == [Q(int(t), int(den)) for t in nums], 'jump coefficients')
        lines.append(f'jump {fmt(x)} {int(b)} {len(ys)}')
        lines.extend(f'coeff {fmt(y)}' for y in ys)
        count += len(ys)
    check(count == 337, 'coefficient count')
    lines += [prefix + fmt(q) for prefix in ('normalized ', 'expanded ', 'value 140 ')]
    cells = []
    for i in range(142):
        y = 2**i*q
        k = (y + Q(1, 2)) // 1
        safe = abs(y-k) + Q(1, 2**32) + 2**i*Q(4, 10**43) <= Q(1, 2)
        cells.append(k if safe else None)
        lines.append(f'cell {i} {k if safe else "?"}')
    check([i for i, k in enumerate(cells) if k is None] == [139, 140, 141], 'cell frontier')
    for n in range(138):
        digit = cells[n+1] - 2*cells[n]
        check(-1 <= digit <= 1, 'signed digit')
        lines.append(f'term {n} {digit} {fmt(Q(digit,2**(n+1)))}')
    unit = 2**138
    bucket = (q * unit) // 1
    check(Q(bucket, unit) < q-Q(4,10**43) and q+Q(4,10**43) < Q(bucket+1,unit),
          'dyadic enclosure')
    old = []
    for i in range(136):
        s = 2**i
        k = (s*bucket + unit//2) // unit
        check(s*Q(bucket+1, unit) + Q(1,128*s) <= k+Q(1,2), 'upper margin')
        check(k-Q(1,2)+min(Q(3,50), Q(2**24,s)) <= s*Q(bucket,unit), 'lower margin')
        check(k == cells[i], 'agreement of the two readers')
        old.append(k)
        lines.append(f'old {i} {k}')
    n = 0
    for i in range(91):
        check(n+7 <= 140, 'precision request')
        y = 2**(n+1)*q
        r = 3*(y-y//1)
        m = n+1+int(1 < r < 2)
        k = (2**m * q + Q(1,2)) // 1
        check(k == old[m], 'old endpoint')
        block = sum(Q(old[t+1]-2*old[t],2**(t+1)) for t in range(n,m))
        check(block == Q(k,2**m)-Q(old[n],2**n), 'block sum')
        lines.append(f'block {i} {n} {m} {k} {fmt(block)}')
        n = m
    check(n == 135 and len(lines) == 877, 'readout length')
    return ('\n'.join(lines) + '\n').encode()


def controls(r, w, result):
    from copy import deepcopy
    def reject(k, msg):
        try:
            expected(*k)
        except ValueError as exc:
            check(str(exc) == msg, 'wrong rejection ' + str(exc))
            return
        raise ValueError('accepted altered input ' + msg)
    t = deepcopy(r)
    t['h'][7][5] = '0'
    reject((t, w), 'integer panels')
    for key in ('w', 'p'):
        t = deepcopy(r)
        t[key][3][4] = '0'
        reject((t, w), 'auxiliary panels')
    for key, index, module in (('plus', 133, 'Reference'), ('minus', 399, 'Reference'),
                               ('matrix', 0, 'RowsA'), ('matrix', 159999, 'RowsH')):
        t = deepcopy(w)
        t['samples']['proposal'][key][index] += 1
        reject((r, t), 'matrix source Lanes' + module)
    t = deepcopy(w)
    t['h'][0][3][-1] = '1'
    reject((r, t), 'jump coefficients')
    t = deepcopy(w)
    t['h'][-1][1] = True
    reject((r, t), 'jump endpoint')
    t = deepcopy(w)
    t['h'][-2][3] = ['0']
    reject((r, t), 'jump coefficients')
    t = deepcopy(w)
    t['integrals']['areaH']['value'] = '0'
    reject((r, t), 'normalized area')
    for data in (result[:-1], result.replace(b'cell 139 ?', b'cell 139 1'),
                 result.replace(b'term 137 0', b'term 137 1'),
                 result.replace(b'old 135 ', b'old 134 '),
                 result.replace(b'block 90 133 135', b'block 90 133 134')):
        check(digest(data) != DIGEST.read_bytes(), 'readout replacement')


def digest(data):
    return (hashlib.sha256(data).hexdigest() + '\n').encode()


