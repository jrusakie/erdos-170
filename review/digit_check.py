#!/usr/bin/env python3
"""Bind a direct reading of the seven signs to the independent-stage transcript."""
from pathlib import Path
import argparse, contextlib, io, json, os, sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import seven
from edition import require

def statement(first):
    numerators=(2,3,6,12,25,50,100,200)
    digits=(first,0,0,1,0,0,0)
    left=[f'Ruler170.Arithmetic.u {i} = {v}' for i,v in enumerate(numerators)]
    right=[f'Ruler170.Arithmetic.delta {i} = {v}' for i,v in enumerate(digits)]
    return ' ∧ '.join(left+right)
def check(raw):
    record=json.loads(raw)
    expected={name+'.'+ext for name in ('correct','changed-first-sign') for ext in ('input','out','err')}
    require(set(record)==expected and raw==encode(record),'digit transcript inventory')
    for key,sign in [('correct',-1),('changed-first-sign',1)]:
        src=record[key+'.input']
        target=statement(sign)
        require(record[key+'.err']=='','digit diagnostics')
        expected_input=('module\nimport Ruler170.FastSigns\n\n'
              '/-! Read the seven signed digits independently from their theorem. -/\n\n'
              'example : '+target+' := by\n  exact Ruler170.Balanced.seven\n#print axioms Ruler170.Balanced.seven\n')
        require(src==expected_input,'explicit statement')
    require(record['correct.out']==seven.AXIOMS+'\n','digit axiom set')
    msg=record['changed-first-sign.out']
    expected=('<stdin>:7:2: error: Type mismatch Ruler170.Balanced.seven has type '+statement(-1)+
              ' but is expected to have type '+statement(1)+' '+seven.AXIOMS)
    require(' '.join(msg.split())==expected,'unexpected failure for changed sign')
def encode(o):
    return json.dumps(o,sort_keys=True,ensure_ascii=True,allow_nan=False)+'\n'
def collect(work):
    raw=encode({f.name:f.read_text(encoding='utf-8') for f in work.iterdir() if f.is_file()})
    check(raw)
    return raw
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('project','vendor','toolchain','work'):
        parser.add_argument('--'+key,type=lambda x:Path(x).resolve(),required=True)
    spec=parser.parse_args()
    tool=spec.toolchain
    w=spec.work
    w.mkdir(parents=True,exist_ok=False)
    paths=[spec.project/'.lake/build/lib/lean',tool/'lib/lean',spec.vendor]
    require(all(p.is_dir() and os.pathsep not in str(p) for p in paths),'Lean path')
    env=dict(HOME=str(w),TMPDIR=str(w),PATH=f'{tool}/bin:/usr/bin:/bin:/usr/sbin:/sbin',
             LANG='en_US.UTF-8',LEAN_SYSROOT=str(tool),LEAN_PATH=os.pathsep.join(map(str,paths)),
             LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1')
    with contextlib.redirect_stdout(io.StringIO()):
        seven.previous()
        seven.checked_inputs()
        seven.check_statement(tool,spec.project,env,w)
    print(collect(w),end='')
if __name__=='__main__':main()
