#!/usr/bin/env python3
"""Compare the two numerical witnesses with the fixed rational Lean panels.

All comparisons that affect acceptance use integers or fractions. Ball
enclosures, inverse tests and the analytic implications have separate proofs.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import comb
from pathlib import Path
import re

FIXED = '67fc2f91fb9c1d513a611ca17922f8104d920e2fe886c5136e57f05cd04282b8'
REGENERATED = '492af9dec29d0c6eaf2580bb59a755e4d01c1f209c8e0953043454a875d7a6a4'
M0 = Q('1.56101782110329920343813586785035540358191931')
A = Q('0.6266007736100923862551236322077038007956727214800062929')
B = Q('0.160197160517235491630022977709940886996095991')
KNOTS = [B,1-5*B,8*B-1,2*B,1-4*B,3*B,1-3*B,4*B,1-2*B,2-8*B,5*B,1-B,6*B,Q(1)]
SCALE = 10**55
RANGE = 10**45

def require(test, issue):
    if not test:
        raise ValueError(issue)

def sha(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()

def panels(path, name):
    """Read the explicit integer lists only. The expression checks bind their interpretation."""
    s = path.read_text(encoding="utf-8")
    prefix = 'def '+name+' : List Panel := ['
    require(s.count(prefix)==1, 'panel header')
    data = s.split(prefix)[1].split('⟩]',1)
    require(len(data)==2, 'missing panel terminator')
    rows = (data[0]+'⟩').split('⟩,')
    out = []
    for i,raw in enumerate(rows):
        if i+1<len(rows):
            raw += '⟩'
        m = re.fullmatch(r'\s*⟨(\d+),\s*(\d+),\s*\[\s*(-?\d+(?:,\s*-?\d+)*)?\s*\]⟩',raw)
        require(m is not None, 'integer row')
        l,r,z = m.groups()
        require(i<13 and [int(l),int(r)]==[RANGE*KNOTS[i],RANGE*KNOTS[i+1]], 'panel domain')
        out.append([int(x) for x in z.split(',')] if z else [])
    require(len(out)==13, 'panel count')
    return out

def read(path):
    d = json.loads(path.read_bytes())
    require(Q(d['a'])==A and Q(d['b'])==B and d['n']==28, 'fixed parameters')
    require([Q(int(l),int(r)) for l,r in d['breaks']]==KNOTS, 'common partition')
    result = {}
    for key in ('h','w','p'):
        rows=d[key]
        require(len(rows)==13 and all(len(z)==28 for z in rows), 'panel dimensions')
        require(all(type(s) is str and re.fullmatch(r'-?\d+\.\d+',s)
                    for z in rows for s in z), 'decimal coefficient')
        v = [[Q(s) for s in z] for z in rows]
        if key in ('h','p'):
            plateau=1/A if key=='h' else -1/A**2
            v[11:]=[[plateau],[plateau]]
        result[key]=v
    return result

def compare_lean(fixed, inputs):
    used=0
    for key,rows in inputs.items():
        for i,(ref,p) in enumerate(zip(rows,fixed[key],strict=True)):
            if key in ('h','p') and i>=11:
                require(ref==[] and p==[1/A if key=='h' else -1/A**2],'exact plateau')
            else:
                require([x*SCALE for x in p]==ref,'fixed coefficients')
                used+=len(p)
    require(used==980,'effective coefficient count')
    return used

def area(rows):
    return sum((r-l)*sum(c/(j+1) for j,c in enumerate(p) if j%2==0)
               for l,r,p in zip(KNOTS[:-1],KNOTS[1:],rows,strict=True))

def bernstein(p):
    """Convert p(2t-1) to the Bernstein basis on [0,1]."""
    n = len(p)-1
    d = [sum((-1)**(k-j)*comb(k,j)*p[k] for k in range(j,n+1))*2**j for j in range(n+1)]
    return [sum(d[j]*comb(i,j)/comb(n,j) for j in range(i+1)) for i in range(n+1)]

def certify(v,depth=0):
    if min(v)>=0:
        return 1
    require(depth<20 and v[0]>=0 and v[-1]>=0, 'derivative sign')
    left,right=[v[0]],[v[-1]]
    while len(v)>1:
        v=[(a+b)/2 for a,b in zip(v,v[1:])]
        left.append(v[0])
        right.append(v[-1])
    return certify(left,depth+1)+certify(right[::-1],depth+1)

def shape(h):
    left=[sum(c*(-1)**k for k,c in enumerate(p)) for p in h]
    right=[sum(p) for p in h]
    jumps=[l-r for l,r in zip(left[1:],right[:-1],strict=True)]
    budget=abs(left[0])+sum(map(abs,jumps))
    pieces=sum(certify(bernstein([j*c for j,c in enumerate(p) if j]))
               for p in h if len(p)>1)
    require(budget<=Q('1.4142e-43'),'jump allowance')
    require(2*(Q('1.5959125')+budget)<=Q('3.1918251'),'variation allowance')
    require(area(h)+2*budget<=Q('0.9344171'),'integral allowance')
    return dict(internal_downward=[i+1 for i,j in enumerate(jumps) if j<0],
                internal_upward=[i+1 for i,j in enumerate(jumps) if j>0],
                derivative_intervals=pieces,abs_initial_and_internal_jumps=str(budget))

def moment(p):
    return 1+area(p)

def signed_requirement(p):
    require(abs(moment(p)+Q('7.02333e-40'))<=Q('1e-45'), 'signed slope moment')

def rejected(test,reason):
    try:
        test()
    except ValueError as e:
        require(str(e)==reason,'unexpected rejection')
        return reason
    raise ValueError('mutation accepted')

def run(project,fixed_file,other_file):
    require(sha(fixed_file)==FIXED and sha(other_file)==REGENERATED,'witness identity')
    d=project/'Ruler170'
    inp={'h':panels(d/'ExactInput.lean','input'),'w':panels(d/'EncloseInput.lean','dualData'),
         'p':panels(d/'EncloseInput.lean','slopeData')}
    fixed,other=read(fixed_file),read(other_file)
    counted=compare_lean(fixed,inp)
    observed={}
    for key,t in [('fixed',fixed),('regenerated',other)]:
        m=A+area(t['h'])
        require(abs(m-M0)<=Q('2e-45'),'nominal mass')
        observed[key]=dict(mass=str(m),signed_slope_moment=str(moment(t['p'])),
                           shape=shape(t['h']))
    require(len(observed['fixed']['shape']['internal_downward'])==9,'fixed joins')
    require(not observed['regenerated']['shape']['internal_downward'],'regenerated joins')
    signed_requirement(fixed['p'])
    controls=[rejected(lambda:signed_requirement(other['p']),'signed slope moment')]
    for key in ('h','w','p'):
        mutant=[list(z) for z in inp[key]]
        mutant[3][7]+=1
        controls.append(rejected(lambda:compare_lean(fixed,{**inp,key:mutant}),'fixed coefficients'))
    delta={k:max(sum(abs(x-y) for x,y in zip(p,q,strict=True))
                 for p,q in zip(fixed[k],other[k],strict=True)) for k in fixed}
    return dict(fixed_sha256=FIXED,regenerated_sha256=REGENERATED,
                coefficient_count=counted,plateau_panels=4,observations=observed,
                signed_moment_difference=str(moment(other['p'])-moment(fixed['p'])),
                nominal_mass_difference=str(area(other['h'])-area(fixed['h'])),
                difference_sup_upper={k:str(v) for k,v in delta.items()},
                rejected_controls=controls)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',required=True,type=Path)
    parser.add_argument('--fixed',required=True,type=Path)
    parser.add_argument('--regenerated',required=True,type=Path)
    a=parser.parse_args()
    print(json.dumps(run(a.project,a.fixed,a.regenerated),sort_keys=True,indent=2))

if __name__=='__main__':
    main()
