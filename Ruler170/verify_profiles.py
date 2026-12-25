#!/usr/bin/env python3
"""Check all profiles, the alternate convergence proof and the circle examples.

The verified solution of edition 436 is an immutable input. OUT must be new.
"""
import argparse, os, re, sys
from pathlib import Path
import verify
from verify import need, digest, read, store, audit, base
from port import once
from profiles import extend

src=base/'profiles'
extra={'SineRotation','Sine','Phases'}
def sources(core=False):
    names={f.name.split('.')[0] for f in src.glob('*.lean*')}
    need(len(names)==48 and 'All' in names and extra<=names,'unexpected profile modules')
    return sorted(names-extra if core else names)
def branch(spec):
    driver=spec/'Replay.lean'
    store(driver,once(read(driver),'importModules #[{module := ' + chr(96)+'Ruler170}] {}',
        'importModules #[{module := '+chr(96)+'Profiles.Phases}] {}'))
    with (spec/'modules.txt').open('a',encoding='utf-8') as f:
        for name in sources(): f.write('Profiles.'+name+'\n')
    roots=read(src/'roots.tsv')
    need(len(roots.splitlines())==180,'profile root count')
    with (spec/'roots.tsv').open('a',encoding='utf-8') as f:f.write(roots)
    audit.external.printNames.extend(['Erdos170.profiles','Erdos170.optimal_shapes','Erdos170.via_profiles',
        'Ruler170.Example.counterexample','Ruler170.Example.no_split','Ruler170.Example.Split',
        'Ruler170.Example.no_three_modes','Ruler170.Example.Rotation.row1',
        'Erdos170.finite_floor','Erdos170.direct_formula','Erdos170.alternative',
        'Ruler170.Example.first_small','Ruler170.Example.possible',
        'Ruler170.Example.no_phases','Ruler170.Example.no_principal'])
    return 'Profiles.Phases'
def inventory(work,out,core=False):
    expected={Path('Profiles',n+'.lean') for n in sources(core)}
    need(expected=={p.relative_to(out/'src') for p in (out/'src').rglob('*.lean')},'source inventory')
    actual={p.relative_to(out/'lib') for p in (out/'lib').rglob('*.olean*')}
    need(actual=={p.with_suffix('.olean'+s) for p in expected for s in ('','.server','.private')},
        'object inventory')
    entries=[]
    for p in sorted(expected):
        name=p.stem
        template=src/p.name
        if not template.exists():template=template.with_suffix('.lean.in')
        fresh=extend.splice(name,read(template),work/'solution/src')
        need(fresh==read(out/'src'/p),'source drift '+name)
        log=read(out/'logs'/(name+'.log'))
        need(not re.search(r'PANIC|sorryAx|declaration uses .sorry.|error[:(]|uncaught exception',log),
             'problem compiling '+name)
        entries.append(out/'src'/p)
    entries += [out/'lib'/p for p in sorted(actual)]
    need(all(p.stat().st_size>0 for p in entries),'empty module')
    print('PROFILE ASSEMBLY',len(expected),'modules',len(actual),'object parts',flush=True)
    return ''.join(digest(p)+'  '+str(p.relative_to(out))+'\n' for p in entries)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('--phase',choices=['all','build','audit','core','finish'],default='all')
    parser.add_argument('--tools',type=Path)
    args=parser.parse_args()
    verify.clean_env()
    work=args.native.resolve(strict=True)
    out=args.out.resolve()
    need(out!=base and base not in out.parents and out!=work and work not in out.parents,
         'choose a separate new working directory')
    if args.phase in ('all','audit'):need(args.tools and args.tools.is_dir(),'missing tools')
    _,lean,_,paths=verify.context('436',work)
    need(verify.assembly('436',work)==read(work/'assembly.sha256'),'native assembly changed')
    lib=work/'solution/lib'
    for path in [lib,*paths]:need(not (path/'Profiles').exists(),'shadowing Profiles')
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,paths))
    if args.phase in ('all','build','core'):
        out.mkdir(parents=True,exist_ok=False)
        built=extend.build(work,out,lean,['All'])
        need(set(built)==set(sources(True)),'missing module in the core')
        store(out/'core.sha256',inventory(work,out,True))
        print('PROFILE CORE VERIFIED',flush=True)
    if args.phase in ('all','build','finish'):
        need(read(out/'core.sha256')==inventory(work,out,True),'core changed')
        need(not (out/'assembly.sha256').exists() and not (out/'audit').exists(),'stale results')
        built=extend.build(work,out,lean,['Phases'],prebuilt=set(sources(True)))
        need(set(built)==set(sources()),'the root does not cover every module')
        store(out/'assembly.sha256',inventory(work,out))
        print('PROFILE BUILD VERIFIED',flush=True)
    if args.phase in ('all','audit'):
        need(read(out/'assembly.sha256')==inventory(work,out),'changed profile assembly')
        os.environ['LEAN_PATH']=os.pathsep.join(map(str,[out/'lib',lib,*paths]))
        audit.run(lean,out/'audit',args.tools.resolve(strict=True),native=True,extension=branch)
        print('PROFILE CHECK PASS',flush=True)
if __name__=='__main__':main()
