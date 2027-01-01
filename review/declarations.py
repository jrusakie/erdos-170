#!/usr/bin/env python3
"""Regenerate and check the transitive axiom inventory with Lean itself."""
from pathlib import Path
import argparse, os, re, subprocess as sp, sys

HERE=Path(__file__).resolve().parent
AXIOMS=[('P','propext'),('C','Classical.choice'),('Q','Quot.sound')]

def need(value, message):
    if not value:
        raise ValueError(message)

def read():
    targets=(HERE/'supplement/targets.tsv').read_text(encoding='utf-8').splitlines()
    rows=(HERE/'declarations.tsv').read_text(encoding='utf-8').splitlines()
    modules={}
    names={}
    for target, row in zip(targets,rows,strict=True):
        name,module,line,kind,role,prior,code=row.split('\t')
        need(target.split('\t')==[name,kind,module,role,prior], ('target',name))
        need(name not in names and re.fullmatch(r"[\w.']+",name),('name',name))
        need(code in ('0','P','QP','CQP'), ('axiom set',name))
        if module not in modules:
            path=HERE.parent/'lean'/(module.replace('.','/')+'.lean')
            modules[module]=path.read_text(encoding='utf-8').splitlines()
        ls=modules[module]
        need(0<int(line)<=len(ls) and name.split('.')[-1] in ls[int(line)-1],('source location',name))
        names[name]=code
    need(len(names)==911,'selection')
    return names

def check(raw,names=None):
    if names is None:
        names=read()
    lines=raw.splitlines()
    for (name,code),reported in zip(names.items(),lines,strict=True):
        axioms=[a for k,a in AXIOMS if k in code]
        suffix='depends on axioms: ['+', '.join(axioms)+']' if axioms else 'does not depend on any axioms'
        need(reported=="'"+name+"' "+suffix,('axiom inventory',name,reported))
    need(raw=='\n'.join(lines)+'\n','transcript')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ('project','vendor','toolchain','work'):
        parser.add_argument('--'+k,type=lambda x:Path(x).resolve(),required=True)
    spec=parser.parse_args()
    tool=spec.toolchain
    w=spec.work
    names=read()
    w.mkdir(parents=True,exist_ok=False)
    program='import Ruler170.WeightLimit\n\n/-! Transitive axiom dependencies of the selected declarations. -/\n\n'
    program+=''.join('#print axioms '+n+'\n' for n in names)
    (w/'Inventory.lean').write_text(program,encoding='utf-8')
    paths=[spec.project/'.lake/build/lib/lean',tool/'lib/lean',spec.vendor]
    need(all(p.is_dir() and os.pathsep not in str(p) for p in paths),'Lean path')
    env=dict(HOME=str(w),TMPDIR=str(w),PATH=f'{tool}/bin:/usr/bin:/bin:/usr/sbin:/sbin',
             LANG='C.UTF-8',LEAN_SYSROOT=str(tool),LEAN_PATH=os.pathsep.join(map(str,paths)),
             LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1')
    result=sp.run([tool/'bin/lean','-j1','-DElab.async=false','Inventory.lean'],cwd=w,env=env,
                  stdin=sp.DEVNULL,stdout=sp.PIPE,stderr=sp.PIPE)
    (w/'stdout').write_bytes(result.stdout)
    (w/'stderr').write_bytes(result.stderr)
    need(result.returncode==0 and not result.stderr,'Lean inventory process')
    check(result.stdout.decode('utf-8'),names)
    sys.stdout.buffer.write(result.stdout)

if __name__=='__main__':
    main()
