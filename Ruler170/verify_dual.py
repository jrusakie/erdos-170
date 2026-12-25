#!/usr/bin/env python3
"""Check the maximum-span interpretation of the answer and the gap-list corollary.

Use the immutable native solution completed for 436. OUT must be new.
"""
import argparse, os, re
from pathlib import Path
import verify
from verify import need, digest, read, store, audit, base, invoke
from port import once
src=base/'dual'
original=base/'upstream/SparseRuler.lean.txt'
prefix='SparseRuler.'
proof=src/'Capacity.lean'
def compare(s):
    need(digest(original)=='4bea61e0c974eef408474a74350f78138e716acab967e783e3a70d9d799d449a',
         'unexpected reference edition')
    ref=read(original)
    block=ref[ref.index('@[expose]'):ref.index('/-- **Wichmann')]
    prop=ref.split('theorem wichmann_conjecture :\n')[1].split(' := by')[0]
    need(s.count(block)==1 and s.count('def WichmannStatement : Prop :=\n'+prop+'\n\n')==1,
         'gap definitions or conjecture changed')
    need(s.count('theorem not_wichmann_conjecture : ¬ WichmannStatement := by\n')==1,
         'missing negation')
    need(re.findall(r'^(?:public )?import (.+)$',s,flags=re.M)==['FormalConjecturesUtil','Ruler170']
         and not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b',s),
         'imports or unproved step')
def controls():
    s=read(proof)
    compare(s)
    for a,b in [('IsMinimal g ∧ IsMaximal g','IsMinimal g ∨ IsMaximal g'),
                ('N < g.sum →','N ≤ g.sum →'),
                ('g.sum + 1','g.sum + 2'),
                ('¬ WichmannStatement','WichmannStatement')]:
        try: compare(once(s,a,b) if a!='g.sum + 1' else s.replace(a,b,1))
        except ValueError as ex:
            need(str(ex) in ('gap definitions or conjecture changed','missing negation'),'unexpected failure')
            print('DUAL rejected',a,flush=True)
        else: raise ValueError('accepted changed statement')
    print('DUAL REFERENCE PASS',flush=True)
def branch(spec):
    driver=spec/'Replay.lean'
    store(driver,once(read(driver),'importModules #[{module := ' + chr(96)+'Ruler170}] {}',
        'importModules #[{module := '+chr(96)+'Capacity}] {}'))
    with (spec/'modules.txt').open('a',encoding='utf-8') as f:f.write('Capacity\n')
    roots=read(src/'roots.tsv')
    names=re.findall(r'^(?:noncomputable )?(def|lemma|theorem) (\w+)',read(proof),re.M)
    need(roots==''.join(('def' if t=='def' else 'thm')+'\t'+prefix+n+'\n' for t,n in names),
         'dual root inventory')
    with (spec/'roots.tsv').open('a',encoding='utf-8') as f:f.write(roots)
    audit.external.printNames.extend([prefix+n for n in ('capacity','complete_iff','saturation',
        'dual_limit','optimal_iff','realize','eventual_exclusion','WichmannStatement',
        'not_wichmann_conjecture')])
    return 'Capacity'
def inventory(out):
    files=[out/'src/Capacity.lean',*[out/'lib'/('Capacity.olean'+s) for s in ('','.server','.private')]]
    need(set(files[1:])==set((out/'lib').glob('*.olean*')) and
        all(p.stat().st_size>0 for p in files) and files[0].read_bytes()==proof.read_bytes(),
        'dual assembly mismatch')
    return ''.join(digest(p)+'  '+str(p.relative_to(out))+'\n' for p in files)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('--phase',choices=['all','build','audit'],default='all')
    parser.add_argument('--tools',type=Path)
    args=parser.parse_args()
    verify.clean_env()
    work=args.native.resolve(strict=True)
    out=args.out.resolve()
    need(out!=base and base not in out.parents and out!=work and work not in out.parents,
         'choose a separate new working directory')
    if args.phase!='build':need(args.tools and args.tools.is_dir(),'missing tools')
    proj,lean,_,paths=verify.context('436',work)
    path=proj/'.lake/packages/formal_conjectures/FormalConjectures/Wikipedia/SparseRuler.lean'
    need(path.read_bytes()==original.read_bytes(),'reference and pinned checkout differ')
    need(verify.assembly('436',work)==read(work/'assembly.sha256'),'native assembly changed')
    lib=work/'solution/lib'
    for d in [lib,*paths]:need(not (d/'Capacity.olean').exists(),'shadowing Capacity')
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[out/'lib',lib,*paths]))
    controls()
    if args.phase!='audit':
        out.mkdir(parents=True,exist_ok=False)
        (out/'src').mkdir()
        (out/'lib').mkdir()
        (out/'src/Capacity.lean').write_bytes(proof.read_bytes())
        log=invoke([lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                    '-o',out/'lib/Capacity.olean','Capacity.lean'],
                   out/'src',out/'Capacity.log',timeout=180)
        need('warning:' not in log and log.count('depends on axioms:')==3,'proof log')
        store(out/'assembly.sha256',inventory(out))
        print('DUAL BUILD PASS',flush=True)
    if args.phase!='build':
        need(read(out/'assembly.sha256')==inventory(out),'changed assembly')
        audit.run(lean,out/'audit',args.tools.resolve(strict=True),native=True,extension=branch)
        print('DUAL CHECK PASS',flush=True)
if __name__=='__main__':main()
