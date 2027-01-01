"""Cross-checks on localization, mixtures and the uniform kernel estimate.

All comparisons involving stored binary64 data use their exact rational
values. JSON decimal tokens here are the shortest round-trip representations
of binary64 operands. This convention does not apply to theorem constants.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import importlib.util
import json
import sys

import numpy as np
from flint import arb, ctx, fmpz_poly

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def doc(path):
    return json.loads(path.read_bytes())


def localization(tree):
    io = module('dataio', tree/'code/lib/dataio.py')
    p = tree/'data/l1fin'
    table = p/'table_K80.npz'
    t = io.load(table)
    w = io.load(p/'table_K80_v3.npz')
    leaves = t['leaves']
    assert len(set(leaves)) == len(leaves) == 12
    assert len(t['claims']) == len(w['claims']) == 401
    assert t.keys() == w.keys() == {'leaves','boxes','x0','claims'}
    for key in ('leaves','x0','boxes'):
        assert not io.equal(t[key], w[key]), key
    assert set(leaves) == set(t['boxes']) == set(t['x0'])
    assert {k:set(v) for k,v in t['claims'].items()} == {k:set(v) for k,v in w['claims'].items()}
    assert all(set(v) <= set(leaves) for v in t['claims'].values())
    differences = []
    for leaf in leaves:
        source = io.load(p/'arb80'/('fin_' + Path(leaf).name))
        stats = source['stats']
        values = {tuple(q['cl']): Q(q['v']) for q in stats}
        assert len(values) == len(stats)
        assert set(values) == {k for k,x in t['claims'].items() if leaf in x}
        for key,bound in values.items():
            first = Q(w['claims'][key][leaf])
            exported = Q(t['claims'][key][leaf])
            assert exported == min(first, bound) and bound >= first
            differences.append(bound - exported)
    assert len(differences) == 2832
    exact = doc(tree/'data/e2run/data_exact.json')
    assert tree/exact['table'] == table
    assert sha256(table.read_bytes()).hexdigest() == exact['sha256']
    assert exact['boxes'] == [Path(leaf).stem for leaf in leaves]
    assert len(exact['quantities']) == 31
    for q in exact['quantities'].values():
        assert q['float'] == float(Q(q['exact']))
    rows = io.load(tree/'data/vcert/gamma_joint.npz')['rows']
    assert [r[0] for r in rows] == exact['boxes']
    for name,l,u,b,p,d,r,e,g,t0,h in rows:
        assert all(type(x) is Q for x in (l,u,b,p,d,r,e,g,t0,h))
        assert Q('0.621922') <= l <= u <= Q('0.630288')
        assert b + p*d + r*e == g <= Q('0.00441565') < Q('0.004416')
        assert t0 + p*d + r*e == h <= Q('0.63281245') < Q(81,128)
    # The six-place truncation is smaller than the joint upper estimate.
    assert Q('0.632812') < max(r[10] for r in rows)
    return dict(leaves=len(leaves), functionals=len(t['claims']), entries=len(differences),
                least_difference=str(min(differences)), greatest_difference=str(max(differences)),
                gamma_upper=str(max(r[8] for r in rows)), joint_upper=str(max(r[10] for r in rows)),
                exact_consumers=len(exact['quantities']))


def region(tree):
    """Integer convolution of the cell suprema, independent of binary64 sums.

    S[j]/unit bounds |m| on cell j of length 1/8. Reflection supplies
    the negative indices. For x in cell k, u in cell j, u-x belongs to
    the two cells j-k-1 and j-k. Scaling by 8^3 accounts for x^2 dx.
    """
    base = tree/'data/asym'
    y = doc(base/'regionA_c20000.json')
    assert y['ok'] is True and (y['c0'],y['U_A'],y['h'],y['L']) == (20000,400,0.125,800)
    n,l,u = 9602,6400,3200
    with np.load(base/'regionA_c20000.npz',allow_pickle=False) as a:
        assert set(a.files) == {'S','H2_up','K1inf_lo'}
        S,H,K = (a[k] for k in ('S','H2_up','K1inf_lo'))
    for v,m in ((S,n),(K,u),(H,u)):
        assert v.dtype == np.float64 and v.shape == (m,) and np.all(v>0) and np.isfinite(v).all()
    unit = max(Q(v).denominator for v in S)
    s = [int(Q(v)*unit) for v in S]
    assert all(Q(k,unit) == Q(v) for k,v in zip(s,S))
    even = s[::-1]+s
    x2 = [max(k*k,(k+1)**2)*even[k+n] for k in range(-l,l)]
    sup = [max(a,b) for a,b in zip(even,even[1:])]
    conv = fmpz_poly(x2)*fmpz_poly(sup)
    tail = Q(y['tail'])
    margins = [Q(H[j])-tail-Q(int(conv[j-1+n+l]),512*unit**2) for j in range(u)]
    assert min(margins) > 0
    C = doc(base/'consts.json')
    a = module('asym_core',tree/'code/asym/core.py')
    with ctx.workprec(196):
        E, X, c = arb(C['E_X']), C['X'], arb(20000)
        assert 0 < X <= 10000 and E > 0
        eps = 12*(arb(C['mu_abs'][2])+2*E/X)/c**2 + 16*E/(3*c**3)
        assert 0 < arb(y['Z1lo']) < 1-eps < 1+eps < arb(y['Z1hi'])
        assert 0 < eps < arb(y['epsZ'])
        power = (arb(11)/5000).exp()
        assert 0 < arb(y['kappa_A']) < arb(13)/10-power
        assert arb(y['coefA']) > arb(72)/10 + power*arb('0.5005044')*arb('0.0484')
        assert arb(y['tail']) > 2*a.EX(800)*a.EX(400)/(3*800**2*400**3)
    scale = Q(y['kappa_A'])*20000**2*Q(y['Z1lo'])**2 / (Q(y['coefA'])*Q(y['Z1hi'])**2)
    ratios = [scale*Q(k)/Q(h) for k,h in zip(K,H)]
    assert min(ratios) > Q(y['min_ratio']) > Q('7.3')
    pieces = y['ratio_by_range']
    assert set(pieces) == {'0-10','10-40','40-100','100-200','200-300','300-400'}
    for label,q in pieces.items():
        first,last = map(int,label.split('-'))
        assert min(ratios[first*8:last*8]) > Q(q)
    return dict(cells=len(ratios), suprema=len(s), unit=str(unit),
                least_reserve=str(min(margins)), least_ratio=str(min(ratios)))


def filters(tree, root):
    f = tree/'data/filtA'
    segments = 0
    for name in ['A','B','C','G43','G80c']:
        d = doc(f/('cert_'+name+'.json'))
        assert d['F1'] is True and d['delta_ok'] is True
        cells = d['leak']
        assert cells[0]['V1'] == d['Vlo'] and cells[-1]['V2'] == d['Vhi']
        for left,right in zip(cells,cells[1:]):
            assert left['V2'] == right['V1']
        for q in cells:
            assert 0 < Q(q['V1']) < Q(q['V2'])
            assert 0 < Q(q['sup_num']) <= Q(q['sup_cert'])
            assert 0 < Q(q['leak_over_V_at_V1']) < Q('0.1')
            segments += 1
    mix = module('mixtures',root/'checks/mixtures.py')
    def data(kind):
        return [json.loads(v) for v in (tree/('data/filtB/cert_'+kind+'.jsonl')).read_bytes().splitlines()]
    def numeric(row):
        return {k:x for k,x in row.items() if k not in ('t_nodes','t_conv','t_total')}
    rows = data('all')
    assert len(rows) == 33 and list(map(numeric,data('sample'))) == list(map(numeric,rows[7:10]))
    shapes = doc(tree/'data/asym/shapes.json')['shapes']
    assert len(shapes) == 26 and shapes[0]['c'] == 358 and shapes[-1]['c_next'] == 41002
    assert rows[0]['c'] == 100
    for i,x in enumerate(rows):
        c,n,w = int(x['c']),x['c_next'],Q(x['eta'])
        assert x['i'] == i and x['ok'] is True and c == x['c'] and c % 2 == n % 2 == 0
        assert c < n and (not i or rows[i-1]['c_next'] == c)
        assert Q(x['lam_lo']) <= Q(11,50*n) < Q(11,50*c) <= Q(x['lam_hi'])
        assert Q(x['eta_needed_by_bounds']) < w < 1
        if i >= 7:
            y = shapes[i-7]
            assert (c,n,w) == (y['c'],y['c_next'],Q(y['eta']))
            eps = Q(1,10**15)
            assert Q(49,2) <= 25*(1-eps)**2 <= w**2*c**3 <= 25*(1+eps)**2
        for key,r,b in [('p21',c//2,False),('p22',c,True)]:
            center,radius = map(Q,x[key])
            assert radius > 0
            raw = mix.moments(r,b)
            p = 2*raw[2]/raw[0]
            assert mix.a(center-radius) < p < mix.a(center+radius), (c,key)
    return dict(fixed_profiles=5, segments=segments, families=len(rows), moments=2*len(rows),
                shared_weights=len(shapes))


def run(tree,root):
    with ctx.workprec(256):
        return dict(localization=localization(tree), region=region(tree), filters=filters(tree,root))
