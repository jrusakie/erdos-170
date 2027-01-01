#!/usr/bin/env python3
"""Compute the enclosures in isolation. Read both intervals using rational arithmetic."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess as sp, sys, tempfile
ROOT=Path(__file__).resolve().parents[1]
def need(test,label):
    if not test:raise ValueError(label)
def digest(b):return hashlib.sha256(b).hexdigest()
M='1.5610178211032992034381358678503554035819193'
CLAIM=('--claim',M,'3.2e-43')
WORK={'mass40':('--digits','40',*CLAIM),'mass100':('--digits','100',*CLAIM),'controls':('--controls',)}
CHECK={'quintic':('checks/quintic.py',),
       'pairs':('checks/regroup.py','--check','checks/candidates/ReadPairs.expected'),
       'enclosures':('checks/enclosures.py','mass40','mass100','controls','--paper','paper/sections'),
       'prior':('checks/literature.py','mass100')}
EXPECTED={'quintic':'QUINTIC PASS 6 signs, 48 coefficients, 2 controls',
          'pairs':'REGROUP PASS 318 states, 452 readings, 9 corruptions rejected, 8 boundary checks',
          'enclosures':'ENCLOSURES OK digits=40,100 controls=6 mutations=5 exact-rational comparisons',
          'prior':'COMPARISON PASS 15 bounds on c^2, 42 places of 1/m_*^2, 2 controls'}
def run(root,cmd):
    env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','TMPDIR','SDKROOT','LANG','LC_ALL')}
    for k in ('OMP','OPENBLAS','MKL','NUMEXPR','VECLIB_MAXIMUM','BLIS'):env[k+'_NUM_THREADS']='1'
    p=sp.run([sys.executable,'-IBu',*cmd],cwd=root,stdin=sp.DEVNULL,env=env,capture_output=True)
    need(p.returncode==0 and not p.stderr,(cmd[0],p.returncode,p.stderr[-500:]))
    return p.stdout.decode('utf8')
def inspect(where,observed):
    need(set(observed)==set(WORK),'incomplete solver logs')
    for k in WORK:
        need(type(observed[k]) is str and 0<len(observed[k])<100000,k)
        (where/k).write_bytes(observed[k].encode('utf8'))
    results={}
    for k,cmd in CHECK.items():
        out=run(ROOT,[str(where/z) if z in WORK else z for z in cmd])
        need(EXPECTED[k] in out.splitlines(),('missing result',k))
        results[k]=out
    return dict(solver=digest((ROOT/'constant.py').read_bytes()),commands=WORK,
                observations=observed,checks=results,verification=CHECK)
def encoded(data):
    return json.dumps(data,sort_keys=True,allow_nan=False,ensure_ascii=True)+'\n'
def check(raw):
    obj=json.loads(raw)
    with tempfile.TemporaryDirectory() as td:
        rebuilt=inspect(Path(td),obj['observations'])
        need(encoded(rebuilt)==raw,'arithmetic transcript mismatch')
def main():
    with tempfile.TemporaryDirectory() as td:
        area=Path(td)
        single=area/'single'
        single.mkdir()
        shutil.copyfile(ROOT/'constant.py',single/'constant.py')
        observed={}
        for k,cmd in WORK.items():
            need(sorted(p.name for p in single.iterdir())==['constant.py'],'unexpected solver inputs')
            observed[k]=run(single,['constant.py',*cmd])
        data=inspect(area,observed)
        need(data['solver']==digest((single/'constant.py').read_bytes()),'changed solver')
        print(encoded(data),end='')
if __name__=='__main__':main()
