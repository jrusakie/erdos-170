#!/usr/bin/env python3
"""Reconstruct, compile and challenge the two Lean editions of Erdős 170."""
import argparse,hashlib,os,platform,re,shutil,subprocess,sys,time,json
from pathlib import Path
base=Path(__file__).resolve().parent
checks=base/'checks'
up=base/'upstream'
sys.path.insert(0,str(checks))
import recover,port,audit,prepare_tools
from recover import need,sha
from graph import digest
versions={'424':('4.24.0','797c613eb9b6d4ec95db23e3e00af9ac6657f24b'),
          '436':('4.36.0','611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9')}
def inventory(modnames):
    return [Path(*s.split('.')).with_suffix('.olean') for s in modnames]
def py(file,*a):return [sys.executable,'-B','-u',file,*a]
def read(p):return p.read_text(encoding="utf-8")
def store(p,s):p.write_text(s,encoding="utf-8")
def clean_env():
    for k in ('LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH','ELAN_TOOLCHAIN','LAKE_OVERRIDE_URLS',
              'LAKE_HOME','LAKE_PACKAGES_DIR','LEAN_CC','LEAN_ABORT_ON_PANIC'):
        os.environ.pop(k,None)
    os.environ.update(LEAN_NUM_THREADS='1',GIT_TERMINAL_PROMPT='0',GIT_CONFIG_GLOBAL=os.devnull,
        GIT_CONFIG_NOSYSTEM='1',GIT_OPTIONAL_LOCKS='0',MATHLIB_NO_CACHE_ON_UPDATE='1',
        LEAN_ABORT_ON_PANIC='1',PYTHONDONTWRITEBYTECODE='1')
def invoke(cmd,wd,log=None,expected=0,timeout=600,diagnostics=True):
    started=time.monotonic()
    p=subprocess.run(cmd,cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout)
    if log is not None:
        with log.open('xb') as f:f.write(p.stdout)
    t=p.stdout.decode(encoding="utf-8")
    if p.returncode!=expected or (diagnostics and re.search(
            r'PANIC|uncaught exception|error(?:\([^)]*\))?:|declaration uses .sorry.|sorryAx',t)):
        print(t[-3000:],flush=True)
        raise ValueError(f'command failed, status {p.returncode}, expected {expected}, log {log}')
    if log:print(log.name,'exit',p.returncode,'seconds',round(time.monotonic()-started,1),flush=True)
    return t
def toolchain(project,edition):
    ver,pin=versions[edition]
    need(read(project/'lean-toolchain').strip()=='leanprover/lean4:v'+ver,'toolchain')
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=project,text=True).strip())
    lean,lake=pref/'bin/lean',pref/'bin/lake'
    os.environ.update(LEAN_SYSROOT=str(pref),PATH=str(pref/'bin')+os.pathsep+os.environ['PATH'])
    lv=invoke([lean,'--version'],project)
    kv=invoke([lake,'--version'],project)
    print(lv.strip(),kv.strip(),sep='\n',flush=True)
    need('version '+ver+',' in lv and pin in lv and 'Lean version '+ver in kv,'Lean/Lake mismatch')
    return lean,lake
def tools(dest,mirrors):
    dest.mkdir(parents=True,exist_ok=False)
    prepare_tools.install(dest,mirrors)
    ex=dest/'lean4export'
    want='cceed21d9bc56107d57ebaece248f0ff4d11fe344b0619d68f3acab05a4a823c'
    need(digest(ex/'Export.lean')==want,'backport drift')
    lean,lake=toolchain(ex,'424')
    rs=dest/'nanoda_lib'
    lock='b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2'
    need(digest(rs/'Cargo.lock')==lock,'Cargo.lock')
    for exe in ['cargo','rustc']:print(invoke([exe,'--version'],rs).strip(),flush=True)
    invoke(['cargo','build','--locked','--release','--jobs','1'],rs,dest/'cargo.log')
    invoke([lake,'build','lean4export'],ex,dest/'exporter.log')
    for k in [ex/'.lake/build/bin/lean4export',rs/'target/release/nanoda_bin']:
        need(k.is_file() and os.access(k,os.X_OK),'missing binary '+k.name)
        print(k.name,digest(k))
    print('TOOLS PASS',flush=True)
def math_inputs(edition,tree):
    s={}
    for k,v in recover.expected().items():
        if not k.endswith('.lean'):continue
        f=tree/k
        need(digest(f)==v,'source '+k)
        s[k]=read(f)
    for f in [base/'Ruler170.lean',*sorted((base/'Ruler170').glob('*.lean'))]:
        s[str(f.relative_to(base))]=read(f)
    paths={k.removeprefix('exact-constant/').removesuffix('.lean').replace('/','.') for k in s}
    need(paths==set(read(checks/'modules.txt').splitlines()),'module inventory drift')
    for k,t in s.items():
        need(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b',t),
             'unexpected token '+k)
    return s
def prepare(ed,out,listings,packages):
    out.mkdir(parents=True,exist_ok=False)
    tree=out/'source'
    recover.materialize(listings or next(up.glob('ARR-*.pdf')),tree)
    originals=math_inputs(ed,tree)
    project=out/'project'
    project.mkdir()
    if ed=='424':
        for name in ['lean-toolchain','lake-manifest.json']:shutil.copyfile(tree/name,project/name)
        spec=read(tree/'lakefile.toml')
        store(project/'lakefile.toml',port.once(spec,'defaultTargets = ["SparseRulers", "ExactConstant"]',
           'defaultTargets = ["SparseRulers", "ExactConstant", "Ruler170"]')+
           '\n# Added verification library\n[[lean_lib]]\nname = "Ruler170"\n')
        for k,t in originals.items():
            f=project/k
            f.parent.mkdir(exist_ok=True,parents=True)
            store(f,t)
    else:
        store(project/'lean-toolchain','leanprover/lean4:v4.36.0\n')
        shutil.copyfile(up/'cross-manifest.json',project/'lake-manifest.json')
        shutil.copyfile(up/'cross-lakefile.toml',project/'lakefile.toml')
    lean,lake=toolchain(project,ed)
    fetch=py(base/'fetch.py',project)
    if packages:fetch.append(packages)
    print('DEPENDENCIES',ed,'local copies' if packages else 'git',flush=True)
    pins=invoke(fetch,project,out/'dependencies.log',timeout=1500)
    print(pins.strip(),flush=True)
    pkg=project/'.lake/packages'
    if ed=='436':
        external=pkg/'formal_conjectures'
        need((external/'FormalConjectures/ErdosProblems/170.lean').read_bytes()==
             (up/'170.lean.txt').read_bytes(),'wrong official file')
        need(digest(external/'lake-manifest.json')==
             '3f9519f8cb3c1106effc1e19cb8b05fb1e32ace95c31be4e172d198fec1c6a30',
             'wrong official dependencies')
    names=sorted({n for text in originals.values() for n in re.findall(
                   r'^import (Mathlib\.[A-Za-z0-9_.]+)',text,re.M)})
    store(out/'imports.txt','\n'.join(names)+'\n')
    if not packages:
        # The full official utility imports all of Mathlib in 4.36.
        if ed=='424':
            invoke([lake,'exe','cache','get','Mathlib.Init'],project,out/'bootstrap.log')
        invoke([lake,'exe','cache','get',*(names if ed=='424' else ['Mathlib'])],
               project,out/'mathlib-cache.log',timeout=3600)
        if ed=='436':invoke([lake,'build','FormalConjecturesUtil'],project,out/'utilities.log',timeout=1800)
    compiled=pkg/'mathlib/.lake/build/lib/lean'
    for f in inventory(names):need((compiled/f).is_file(),'missing dependency '+str(f))
    if ed=='436':
        ld=external/'.lake/build/lib/lean'
        need((ld/'FormalConjecturesUtil.olean').is_file(),'missing utilities')
        need(not (ld/'FormalConjectures/ErdosProblems/170.olean').exists(),'precompiled question')
    print('IMPORTED MATHLIB MODULES',len(names),'direct')
    need(not (project/'.lake/build').exists(),'precompiled project')
    print('SETUP PASS',ed,flush=True)
def context(ed,out):
    project=out/'project'
    lean,lake=toolchain(project,ed)
    raw=(project/'lake-manifest.json').read_bytes()
    source=out/'source'
    need(raw==(source/'lake-manifest.json' if ed=='424' else up/'cross-manifest.json').read_bytes(),
        'changed package manifest')
    if ed=='424':
        need(digest(source/'lake-manifest.json')==recover.expected()['lake-manifest.json'],'manifest')
    else:
        need(sha(raw)=='294b7dc798dd3d6ccf971a0a477e129fc109f99ee72484560732ba2dfd3f34ef','manifest')
    package=project/'.lake/packages'
    paths=[]
    for dep in json.loads(raw)['packages']:
        folder=package/dep['name']
        need(invoke(['git','--no-optional-locks','rev-parse','HEAD'],folder).strip()==dep['rev'],
             'package drift '+dep['name'])
        where=folder/'.lake/build/lib/lean'
        if where.is_dir():paths.append(where)
    modules=read(checks/'modules.txt').splitlines()
    for where in paths:
        for f in [*inventory(modules),Path('FormalConjectures/ErdosProblems/170.olean')]:
            need(not (where/f).exists(),'shadowing project module '+str(f))
    return project,lean,lake,paths
def check_sources(ed,out):
    originals=math_inputs(ed,out/'source')
    if ed=='424':
        project=out/'project'
        for k,t in originals.items():need(read(project/k)==t,'modified module '+k)
        return project,project/'.lake/build/lib/lean',originals
    tree=port.inputs(out/'source')
    project=out/'solution/src'
    texts={}
    for f in sorted(project.rglob('*.lean')):
        rel=f.relative_to(project)
        name='.'.join(rel.with_suffix('').parts)
        t=port.patch(name,port.convert(name,tree[name]))
        need(read(f)==t,'modified module '+name)
        texts[str(rel)]=t
    return project,out/'solution/lib',texts
def assembly(ed,out):
    wd,lib,texts=check_sources(ed,out)
    expected={Path(k.removeprefix('exact-constant/')).with_suffix('.olean') for k in texts}
    actual={p.relative_to(lib) for p in lib.rglob('*.olean')}
    need(expected==actual,'object file mismatch '+str(actual^expected))
    need(len(expected)==(55 if ed=='424' else 48),'unexpected module count')
    objects=[]
    for p in sorted(expected):
        parts=[p] if ed=='424' else [p,p.with_suffix('.olean.private'),p.with_suffix('.olean.server')]
        for r in parts:
            need((lib/r).stat().st_size>0,'empty module '+str(r))
            objects.append(lib/r)
    files=[wd/k for k in sorted(texts)]+objects
    print('ASSEMBLY',ed,len(expected),'modules',len(objects),'object parts',flush=True)
    return ''.join(digest(p)+'  '+str(p.relative_to(out))+'\n' for p in files)

def build(ed,out):
    project,lean,lake,paths=context(ed,out)
    need(not (out/'assembly.sha256').exists(),'existing assembly')
    logs=out/'build'
    logs.mkdir(exist_ok=False)
    if ed=='424':
        check_sources(ed,out)
        need(not (project/'.lake/build').exists(),'project already built')
        # Serialize heavy branches before asking Lake for all three real targets.
        targets=('SparseRulers.Basic Bridge SparseRulers.Fold SparseRulers.Reduce '
                 'ProjectedCylinder FromMatchings MeasureGrid MatchingSample Transfer '
                 'DensePeriods Variational SimplexMoments FactorialSeries PolynomialFormula '
                 'SparseRulers ExactConstant Ruler170.Algorithm Ruler170.Answer Ruler170.Witness '
                 'Ruler170.Comparison Ruler170.Leech Ruler170.Arithmetic Ruler170.Beginning '
                 'Ruler170').split()
        built=[]
        for i,k in enumerate(targets):
            print('BEGIN',k,flush=True)
            result=invoke([lake,'build',k],project,logs/f'{i:02d}-{k}.log',timeout=480)
            need('Build completed successfully' in result,'unfinished '+k)
            built+=re.findall(r'\] Built ([\w.]+)(?=\s|$)',result)
        modules=read(checks/'modules.txt').splitlines()
        need(sorted(m for m in built if m in modules)==sorted(modules),'not all modules built: '+
             str(set(modules)-set(built)))
        final=invoke([lake,'--no-build','build','ExactConstant','SparseRulers','Ruler170'],
               project,logs/'all.log')
        need('All targets up-to-date' in final,'Lake targets')
    else:
        os.environ['LEAN_PATH']=os.pathsep.join(map(str,paths))
        port.build(out/'source',out/'solution',lean,[])
        final='\n'.join(read(p) for p in sorted((out/'solution/logs').glob('*.log')))
        store(logs/'all.log',final)
    for name in ['Erdos170.erdos170','Erdos170.erdos170.explicit',
            'Erdos170.erdos170.existing_bounds','Erdos170.minimum_eq',
            'Ruler170.Unrestricted.exclusion','SparseRulers.PolynomialFormula.ruler_minimum_exact']+(
            [] if ed=='424' else ['Erdos170.erdos170.minimum','Erdos170.erdos170.modulus',
                                   'Ruler170.Boundary.uncovered']):
        need("'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in final,
             'missing declaration or axioms: '+name)
        print('STANDARD',name)
    store(out/'assembly.sha256',assembly(ed,out))
    print('BUILD PASS',ed,flush=True)

def check(ed,out,toolpath,external):
    project,lean,lake,paths=context(ed,out)
    need(assembly(ed,out)==read(out/'assembly.sha256'),'changed assembly')
    lib=project/'.lake/build/lib/lean' if ed=='424' else out/'solution/lib'
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[lib,*paths]))
    audit.run(lean,out/'audit',toolpath,ed=='436',external)
    print('CHECK PASS',ed,'Nanoda' if external else 'NO EXTERNAL CHECK',flush=True)

def compare(out):
    project,lean,lake,paths=context('436',out)
    work=out/'reference'
    work.mkdir(parents=True,exist_ok=False)
    src,lib=work/'src',work/'lib'
    head=invoke(py(checks/'upstream.py',src),project,work/'bridge.log')
    need(head.startswith('SOURCE definitions, F'),'source bridge')
    orig='FormalConjectures/ErdosProblems/170'
    need((src/(orig+'.lean')).read_bytes()==(up/'170.lean.txt').read_bytes(),'reference copied')
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[lib,*paths]))
    def test(name,rc):
        obj=lib/(name+'.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        run=invoke([lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
            '-o',obj,name+'.lean'],src,work/(name.split('/')[-1]+'.log'),
            expected=rc,diagnostics=False,timeout=240)
        need('PANIC' not in run and 'uncaught exception' not in run and
             'timeout' not in run and 'unknownIdentifier' not in run,'wrong failure')
        if rc==0:need(obj.exists() and ': error' not in run,'bad reference build')
        return run
    actual=test(orig,0)
    need(actual.count('declaration uses ')==3 and actual.count('sorry')==3,
         'unexpected reference placeholders')
    result=test('OfficialCheck',0)
    ax=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",result,re.M)
    valid=['UpstreamCheck.'+k for k in ('coverage','domains','trivial','minimum','target',
                                          'lower','upper','existing')]
    others=['UpstreamCheck.external_control','Erdos170.erdos170.answer','Erdos170.erdos170',
            'Erdos170.erdos170.existing_bounds']
    need([n for n,_ in ax]==valid+others,'unexpected axiom print inventory')
    for n,s in ax:
        ls=set(s.split(', '))
        if n in valid:
            need(ls<={'propext','Quot.sound','Classical.choice'},'tainted identity '+n)
            print('BRIDGE',n,'rfl')
        else:
            need('sorryAx' in ls,'external control lost expected hole')
            print('EXTERNAL expected sorryAx',n)
    errors=test('AlteredCheck',1)
    neg=read(src/'AlteredCheck.lean').splitlines()
    markers=[i+1 for i,line in enumerate(neg) if line.startswith('theorem ')]
    failures=[(int(l),msg) for l,msg in re.findall(
        r'^AlteredCheck.lean:(\d+):[0-9]+: error: (.+)$',errors,re.M)]
    need(len(markers)==4 and len(failures)==errors.count(': error')==7,
         'unexpected mutation count')
    for j,line in enumerate(markers):
        group=[msg for l,msg in failures if line<=l< (markers+[len(neg)+1])[j+1]]
        if j<3:
            need(len(group)==2 and group[0].startswith('Not a definitional equality') and
              group[1].startswith('Type mismatch'),'wrong type control')
        else:
            need(len(group)==1 and group[0].startswith('Tactic '+chr(96)+'rfl'+chr(96)+' failed'),
                 'wrong quantifier control')
        print('BRIDGE rejected',neg[line-1].split()[1])
    need(errors.count('is not definitionally equal to the right-hand side')==4,
         'unrelated errors in controls')
    print('COMPARISON PASS',len(valid),'identities',len(others),'external controls 4 changes',flush=True)

def main():
    clean_env()
    print('SYSTEM',platform.system(),platform.machine(),'Python',platform.python_version(),flush=True)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('edition',choices=['424','436','tools'])
    p.add_argument('out',type=Path)
    p.add_argument('--listings',type=Path,help='verified PDF or extracted tree')
    p.add_argument('--packages',type=Path,help='matching Lake packages for local cache reuse')
    p.add_argument('--mirrors',type=Path,help='local Git repositories for the checker tools')
    p.add_argument('--tools',type=Path,help='directory prepared by the tools subcommand')
    p.add_argument('--phase',choices=['all','prepare','build','compare','audit'],default='all')
    p.add_argument('--no-external',action='store_true',help='skip the independent implementation')
    a=p.parse_args()
    def canon(x):return x.resolve(strict=True) if x else None
    out=a.out.resolve()
    need(out!=base and base not in out.parents,'select a new work folder outside the kit')
    if a.edition=='tools':
        tools(out,canon(a.mirrors))
        return
    if a.phase in ['all','audit'] and not a.no_external:
        need(a.tools and a.tools.is_dir(),'prepare checker tools first, or use --no-external')
    if a.phase in ['prepare','all']:prepare(a.edition,out,canon(a.listings),canon(a.packages))
    if a.phase in ['build','all']:build(a.edition,out)
    if a.edition=='436' and a.phase in ['compare','all']:compare(out)
    if a.phase=='compare' and a.edition!='436':sys.exit('comparison uses edition 436')
    if a.phase in ['audit','all']:check(a.edition,out,canon(a.tools),not a.no_external)

if __name__=='__main__':main()
