#!/usr/bin/env python3
"""Check a freshly built Short170 project. Output must be a new directory."""
from pathlib import Path
import argparse, os, re, json, shutil, subprocess, sys
sys.dont_write_bytecode=True
from spec import check, compare, segment, read, require, sha
import graph, audit
here=Path(__file__).resolve().parent
pin='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
def run(cwd,*args):
    return subprocess.check_output(args,cwd=cwd,text=True,timeout=120).strip()
def context(root):
    for k in ('LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH','ELAN_TOOLCHAIN','LAKE_OVERRIDE_URLS',
              'LAKE_HOME','LAKE_PACKAGES_DIR','LEAN_CC'):
        os.environ.pop(k,None)
    os.environ.update(LEAN_NUM_THREADS='1',GIT_TERMINAL_PROMPT='0',GIT_CONFIG_GLOBAL=os.devnull,
        GIT_CONFIG_NOSYSTEM='1',GIT_OPTIONAL_LOCKS='0',MATHLIB_NO_CACHE_ON_UPDATE='1',
        LEAN_ABORT_ON_PANIC='1',PYTHONDONTWRITEBYTECODE='1')
    lean=Path(run(root,'lean','--print-prefix'))/'bin/lean'
    version=run(root,lean,'--version')
    print(version)
    require('version 4.36.0' in version and pin in version,'different Lean')
    check(root)
    src=compare(root)
    target=read(here/'OfficialCheck.lean')
    fixed=segment(src,'open scoped Topology','def erdos170.answer').replace('@[category API, AMS 5]\n','')
    require(fixed==segment(target,'open scoped Topology','/-- The upstream question'),
            'reference families differ')
    slot=segment(src,'lemma erdos170 : Filter.Tendsto',' := by sorry').split(' : ',1)[1]
    require('def Target (x : ℝ) : Prop :=\n  '+slot.replace('erdos170.answer','x')+'\n' in target,
            'reference slot mismatch')
    body=segment(src,'lemma erdos170.existing_bounds',' := by sorry').split(' :\n',1)[1]
    require('def Existing : Prop :=\n'+body+'\n' in target,'reference bounds header')
    for b in ('lower_bound','upper_bound'):
        require(segment(src,'noncomputable abbrev '+b+' := ','\n') in target,'bounds source')
    paths=[]
    records=json.loads(read(root/'lake-manifest.json'))['packages']
    for dep in records:
        d=root/'.lake/packages'/dep['name']
        require(run(d,'git','rev-parse','HEAD')==dep['rev'] and
                not run(d,'git','status','--porcelain','--untracked-files=no'),'drift '+dep['name'])
        where=d/'.lake/build/lib/lean'
        if not where.is_dir():continue
        for n in graph.mods:
            require(not (where/Path(*n.split('.')).with_suffix('.olean')).exists(),'shadowing '+n)
        require(not (where/'FormalConjectures/ErdosProblems/170.olean').exists(),'precompiled question')
        paths.append(where)
    print('DEPENDENCIES PASS',len(records))
    lib=root/'.lake/build/lib/lean'
    wanted={Path(*n.split('.')).with_suffix('.olean'+extra)
        for n in graph.mods for extra in ('','.server','.private')}
    actual={p.relative_to(lib) for p in lib.rglob('*.olean*') if not p.name.endswith('.hash')}
    require(actual==wanted,'module inventory difference '+str((wanted^actual))[:800])
    require(all((lib/k).stat().st_size>0 for k in wanted),'empty object')
    print('ASSEMBLY PASS',len(graph.mods),'modules',len(wanted),'objects')
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[lib,*paths]))
    os.environ['LEAN_SYSROOT']=str(lean.parent.parent)
    return lean,read(here/'sources.sha256')+''.join(sha(lib/k)+'  '+(lib/k).relative_to(root).as_posix()
                                  +'\n' for k in sorted(wanted))
def typecheck(lean,out):
    out.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ['LEAN_PATH'])
    def test(name,expected):
        file=name+'.lean'
        src=here/(file+('.in' if expected else ''))
        shutil.copyfile(src,out/file)
        obj=name+'.olean'
        p=subprocess.run([lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
            '-o',obj,file],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
        text=p.stdout.decode('utf-8')
        (out/(name+'.log')).write_bytes(p.stdout)
        require(p.returncode==expected and not re.search(
            'PANIC|sorryAx|declaration uses .sorry.|timeout|unknownIdentifier|uncaught exception',text),
            'unexpected result '+text[-1300:])
        if not expected:require((out/obj).is_file() and ': error' not in text,'missing comparison')
        return text
    pos=test('OfficialCheck',0)
    ax=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",pos,re.M)
    valid=['UpstreamCheck.'+k for k in ('coverage','domains','trivial','minimum','target',
                                          'lower','upper','existing','instantiated')]
    others=['Erdos170.erdos170.answer','Erdos170.erdos170','Erdos170.erdos170.existing_bounds']
    require([n for n,_ in ax]==valid+others,'unexpected axiom print inventory')
    for n,s in ax:
        require(set(s.split(', '))<=graph.allowed,'tainted comparison '+n)
        if n in valid:print('IDENTITY',n,'rfl')
    errors=test('AlteredCheck',1)
    neg=read(out/'AlteredCheck.lean').splitlines()
    markers=[i+1 for i,line in enumerate(neg) if line.startswith('theorem ')]
    failures=[(int(l),msg) for l,msg in re.findall(
        r'^AlteredCheck.lean:(\d+):[0-9]+: error: (.+)$',errors,re.M)]
    require(len(markers)==4 and len(failures)==errors.count(': error')==7,
         'unexpected mutation count')
    for j,line in enumerate(markers):
        group=[msg for l,msg in failures if line<=l< (markers+[len(neg)+1])[j+1]]
        if j<3:
            require(len(group)==2 and group[0].startswith('Not a definitional equality') and
              group[1].startswith('Type mismatch'),'wrong type control')
        else:
            require(len(group)==1 and group[0].startswith('Tactic '+chr(96)+'rfl'+chr(96)+' failed'),
                 'wrong quantifier control')
        print('BRIDGE rejected',neg[line-1].split()[1])
    require(errors.count('is not definitionally equal to the right-hand side')==4,
         'unrelated errors in controls')
    print('COMPARISON PASS 9 identities 4 changes',flush=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    parser.add_argument('--project',type=Path,default=here.parent)
    parser.add_argument('--phase',choices=['all','seal','compare','kernel','external'],default='all')
    parser.add_argument('--nanoda',type=Path)
    opt=parser.parse_args()
    root=opt.project.resolve(strict=True)
    out=opt.out.resolve()
    require(root!=out and root not in out.parents,'use a new folder outside the project')
    if opt.phase in ('external','all'):
        require(opt.nanoda and opt.nanoda.is_file(),'specify --nanoda PATH to the pinned nanoda_bin')
    lean,marks=context(root)
    if opt.phase in ('seal','all'):
        out.mkdir(parents=True,exist_ok=False)
        (out/'inventory.sha256').write_bytes(marks.encode())
        print('SEALED',sha(out/'inventory.sha256'),flush=True)
    require(read(out/'inventory.sha256')==marks,'artifacts changed')
    if opt.phase in ('compare','all'):
        typecheck(lean,out/'comparison')
    if opt.phase in ('kernel','external','all'):
        audit.run(lean,out/'audit',opt.nanoda,opt.phase)
    print('CHECK PASS',opt.phase,flush=True)
if __name__=='__main__': main()
