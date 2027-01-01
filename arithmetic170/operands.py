"""Audit what both programs actually compared. Never read or modify the article.
Do not infer a proof of an analytical hypothesis from this operand audit.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys,collections,json,argparse,decimal
if not __debug__:raise RuntimeError('Assertions required')
def allocation(claims):
    # Independently reduce all finite decimals in millionths. No floating point.
    shares=claims['shares']
    assert set(shares)=={'available','cluster','gap','gap cubic','excess','excess cubic'}
    parts={}
    for k,row in shares.items():
        assert len(row)==3
        parts[k]=[]
        for item in row:
            a,b=(item+'.').split('.')[:2]
            assert a.isdigit() and (not b or b.isdigit()) and len(b)<=6 and item.count('.')<=1
            q=int(a)*1000000+int(b.ljust(6,'0'))
            assert Q(q,1000000)==Q(item)
            parts[k].append(q)
    cap=parts.pop('available')
    total=[sum(column) for column in zip(*parts.values(),strict=True)]
    left=[a-b for a,b in zip(cap,total,strict=True)]
    assert cap==[41000,1000000,250000] and total==[40226,800000,250000]
    assert left==[774,200000,0]
    return dict(unit='1/1000000',components=parts,totals=total,available=cap,remainders=left)
def enclosing(lo,hi,unit):
    # Additional readable interval for the operands. Preserve the exact fractions as well.
    grid=unit/1000000
    a,b=lo//grid,-((-hi)//grid)
    assert (a-1)*grid<lo<=hi<(b+1)*grid and a*grid<=lo and hi<=b*grid
    return dict(lower=a,upper=b,unit=str(grid))
def audit(reader,tree,cert,v,claims,expected):
    applied={r['id'] for r in v.steps_table() if r['kind']!='generator'}
    assert len(applied)==163
    selected={reader.Group.c.__code__:'c',reader.Group.p.__code__:'p',reader.Group.t.__code__:'t'}
    values={};groups={};source=[]
    def record(frame,event,arg):
        if event!='call' or frame.f_code not in selected:return
        p=frame.f_locals;tag=selected[frame.f_code];g=p['self'].name
        name=p['key'] if tag=='c' else g+('.printed-' if tag=='p' else '.')+p['key']
        assert name not in values
        if tag=='c':
            raw=p['found'];value=Q(raw);d=claims['claims'][name]
            assert d['group']==g and Q(d['value'])==Q(d['rational'])
            limit=Q(d['value']);kind=d['relation'];m=value-limit
            if kind.startswith('<'):m=-m
            if kind in ('<','>'):assert m>0,name
            elif kind in ('<=','>='):assert m>=0,name
            else:assert kind=='=' and m==0,name
            row=dict(category='numeric',raw_type=type(raw).__name__,operand=str(value),
                     limit=str(limit),direction=kind,margin=str(m))
        elif tag=='p':
            d=claims['printed'][name];assert d['group']==g
            first=p['lo'];last=first if p['hi'] is None else p['hi']
            a,b=Q(first),Q(last)
            c=Q(d['value']);u=Q(10)**decimal.Decimal(d['value']).as_tuple().exponent
            assert c==Q(d['rational']) and u==Q(d['unit'])
            assert c-2*u<=a<=b<=c+2*u,name
            dist=max(abs(c-a),abs(b-c))/u
            row=dict(category='presentation',lower=str(a),upper=str(b),decimal=d['value'],
                     unit=str(u),enclosing_grid=enclosing(a,b,u),
                     decimal_position='upper' if c>b else 'lower' if c<a else 'inside',
                     maximum_distance_units=str(dist),inside_nearest_cell=dist<Q(1,2))
        else:
            assert bool(p['ok']) is True,name
            row=dict(category='predicate',passed=True,observed_type=type(p['ok']).__name__)
        values[name]=dict(group=g,**row)
    assert sys.getprofile() is None
    for g in v.GROUPS:
        try:
            sys.setprofile(record)
            checks,files=reader.run(g,str(tree),str(cert),applied)
        finally:sys.setprofile(None)
        assert all(t['ok'] is True for t in checks)
        assert len(checks)==len([i for i in values.values() if i['group']==g])
        for r in checks:
            found=values[r['id']]
            assert found['group']==g
            if found['category']=='numeric':assert r['relation']==found['direction'] and Q(r['claimed'])==Q(found['limit'])
            elif found['category']=='presentation':assert r['relation']=='prints as' and r['claimed']==found['decimal']
            else:assert r['relation']=='is' and r['claimed']=='true'
        groups[g]=dict(collections.Counter(values[t['id']]['category'] for t in checks))
        source+=checks
    assert len(source)==len(values)==527 and list(values)==[t['id'] for t in source]
    if expected is not None:assert source==expected
    numeric={k:r for k,r in values.items() if r['category']=='numeric'}
    printed={k:r for k,r in values.items() if r['category']=='presentation'}
    assert len(numeric)==317 and set(numeric)==set(claims['claims'])
    assert len(printed)==113 and set(printed)==set(claims['printed'])
    zero=[k for k,q in numeric.items() if Q(q['margin'])==0 and q['direction']!='=']
    n_eq=sum(q['direction']=='=' for q in numeric.values());assert n_eq==15
    far=[k for k,q in printed.items() if not q['inside_nearest_cell']]
    exact=allocation(claims)
    assert zero==['assembly.spare'] and numeric['assembly.spare']['direction']=='>='
    assert Q(numeric['assembly.spare']['operand'])==Q(exact['unit'])*exact['remainders'][0]
    assert values['assembly.shares']['passed']
    assert len([r for r in values.values() if r['category']=='predicate'])==97
    return dict(allocation=exact,observed=values,counts=groups,declared_equalities=n_eq,non_strict_at_threshold=zero,
        positive_margins=len(numeric)-n_eq-len(zero),printed_outside_open_nearest_cell=far)
