#!/usr/bin/env python3
"""Build a closed Lean environment for pinned macOS or Linux toolchains.

Independent readers should use a new directory outside the checkout. The
reference digests are commitments, never object inputs to the full build.
"""
import argparse, concurrent.futures, gzip, hashlib, json, os, platform, re
import shutil, subprocess as sp, sys, tempfile, time
from pathlib import Path
from datetime import datetime, timezone

REVIEW = Path(__file__).resolve().parent
ROOT = REVIEW.parent
sys.path.insert(0,str(REVIEW))
import nanoda as kernel
SPEC = REVIEW/'spec'
LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SOURCES = '129ca2b3c6c78528ed410e9c980d614e2d7554e01b402b7165d5906644c834b4'
OBJECTS = '2b212905324e1112504d8fdbdb99314bd982545d664c0722be0e6fea14e36791'
EXT = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
BASE = 'https://cache.mathlib.org/mathlib4-master/f/'
def require(ok, label):
    if not ok:
        raise ValueError(label)
def read(path):
    if path.suffix=='.gz':
        return json.load(gzip.open(path))
    return json.loads(path.read_bytes())
def write(path, data):
    with path.open('x') as out:
        json.dump(data, out, sort_keys=True, indent=2)
        out.write('\n')
def sha(path):
    with path.open('rb') as src:
        return hashlib.file_digest(src,'sha256').hexdigest()
def digest(rows):
    return hashlib.sha256(''.join(f'{v}  {k}\n' for k,v in rows).encode()).hexdigest()
def files(parent):
    for directory, dirs, names in os.walk(parent):
        for sub in dirs+names:
            require(not (Path(directory)/sub).is_symlink(), ('symbolic link', directory,sub))
        for name in names:
            f=Path(directory)/name
            require(f.is_file(), f)
            yield str(f.relative_to(parent))
def verify_tree(directory, expected):
    require(set(files(directory))==expected.keys(), ('file set',directory))
    def one(name):
        require(sha(directory/name)==expected[name], ('digest mismatch',name))
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        list(pool.map(one, expected, chunksize=8))
    return digest(sorted(expected.items()))
def spec():
    plan=read(SPEC/'plan.json')
    order=plan['order']
    require(plan['roots']==['Ruler170.WeightLimit'] and len(order)==len(set(order))==2749 and
            set(order)==plan['sources'].keys(),'module set')
    seen=set()
    for name in order:
        require(set(plan['sources'][name]['own'])<=seen,('build order',name))
        seen.add(name)
    todo=plan['roots'].copy()
    while todo:
        n=todo.pop()
        if n in seen:
            seen.remove(n)
            todo.extend(plan['sources'][n]['own'])
    require(not seen,('unreachable modules',len(seen)))
    source={n.replace('.','/')+'.lean': plan['sources'][n]['source'] for n in sorted(order)}
    require(digest(source.items())==SOURCES==plan['sha256'],'source commitment')
    ref=read(SPEC/'objects.json.gz')
    require(set(order)==ref.keys(),'baseline module set')
    objects={}
    for n,outputs in ref.items():
        name=Path(n.replace('.','/'))
        require(set(outputs)=={name.name+ext for ext in EXT},('baseline output set',n))
        objects.update({str(name.parent/key):value for key,value in outputs.items()})
    require(len(objects)==13745 and digest((str(k),objects[str(k)]) for k in sorted(map(Path,objects)))==OBJECTS,
            'historical inventory')
    return plan,source,objects
def vendor_data():
    rows=read(SPEC/'ltars.json.gz')
    lib=read(SPEC/'vendor.json.gz')
    require(len({x['name'] for x in rows})==len(rows)==9117,'external archives')
    require(len(lib)==45585 and all(not n.startswith(('Ruler170','FormalConjectures')) for n in lib),'vendor scope')
    for r in rows:
        require(re.fullmatch(r'[0-9a-f]{16}\.ltar',r['name']) and
                r['trace'].endswith('.trace') and '..' not in Path(r['trace']).parts and
                not Path(r['trace']).is_absolute(),'archive names')
    return rows,lib
def unpack(toolchain, cache, work):
    rows,lib=vendor_data()
    dest=work/'vendor'
    dest.mkdir()
    for i in range(0,len(rows),160):
        with tempfile.TemporaryDirectory(dir=work/'tmp') as tmp:
            t=Path(tmp)
            batch=rows[i:i+160]
            names=[]
            for row in batch:
                f=cache/row['name']
                require(not f.is_symlink() and f.stat().st_size==row['bytes'] and sha(f)==row['sha'],f)
                names.append(str(f))
            sp.run([toolchain/'bin/leantar','--jobs','4','-x','-j','-'],cwd=t,input=json.dumps(names),
                   text=True,check=True,env={'HOME':str(work/'home'),'PATH':'/usr/bin:/bin','RAYON_NUM_THREADS':'4'})
            for row in batch:
                base=row['trace'].removesuffix('.trace')
                for ext in EXT:
                    k=row['key'].split('/lib/lean/',1)[1]+ext
                    src=t/(base+ext)
                    final=dest/k
                    owner,h,size=lib[k]
                    require(row['key'].split('/')[0]==owner and src.resolve()==src and src.stat().st_size==size
                            and sha(src)==h and not final.exists(),k)
                    final.parent.mkdir(parents=True,exist_ok=True)
                    src.rename(final)
        if i%1600==0:
            print('Archives checked',i+len(batch),'of',len(rows),flush=True)
    return verify_tree(dest,{k:v[1] for k,v in lib.items()})
def fetch(cache):
    cache.mkdir(parents=True,exist_ok=True)
    rows,_=vendor_data()
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        for i in range(0,len(rows),100):
            batch=[r for r in rows[i:i+100] if not (cache/r['name']).exists()]
            if not batch:continue
            cfg=''.join('url = "'+BASE+r['name']+'"\noutput = "'+r['name']+'"\n' for r in batch)
            sp.run(['/usr/bin/curl','-q','--fail','--silent','--show-error','--retry','4','--max-time','120',
                    '--parallel','--parallel-max','12','--config','-'],input=cfg,text=True,cwd=tmp,check=True)
            for row in batch:
                f=Path(tmp)/row['name']
                require(f.stat().st_size==row['bytes'] and sha(f)==row['sha'],row['name'])
                f.rename(cache/f.name)
        for row in rows:
            require(sha(cache/row['name'])==row['sha'],row['name'])
def leanlib(toolchain):
    base=toolchain/'lib/lean'
    ls=sorted(files(base))
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        return digest(zip(ls,pool.map(lambda k:sha(base/k),ls)))
def library_record(target):
    spec=read(SPEC/'distributions.json')[target]
    require(spec['lib_lean_files']==15554 and re.fullmatch(r'[a-f0-9]{64}',spec['library_sha256']),'library commitment')
    return spec
def distribution(toolchain):
    platforms={('darwin','arm64'):'apple',('linux','x86_64'):'linux'}
    target=platforms.get((sys.platform,platform.machine()))
    require(target,'Supported profiles are macOS on Apple silicon and Linux on x86_64')
    tools=read(SPEC/(target+'-tools.json'))
    for name,h in tools.items():
        require(sha(toolchain/'bin'/name)==h,('tool',name))
    require(sp.check_output([toolchain/'bin/lean','--githash'],text=True).strip()==LEAN_COMMIT,'Lean commit')
    library=leanlib(toolchain)
    require(library==library_record(target)['library_sha256'],'Lean library does not match the pinned distribution')
    return target,tools,library
def setup(work,toolchain,nanoda,cache):
    require(not work.is_relative_to(ROOT) and not work.exists(),'use a new work directory outside the repository')
    require(':' not in str(work) and work.is_absolute(),'work path')
    plan,source,objects=spec()
    target,tools,library=distribution(toolchain)
    kernel_info=kernel.read(nanoda)
    require({str(f.relative_to(ROOT/'lean')) for f in (ROOT/'lean').rglob('*.lean')}==source.keys(),'source list')
    require(plan['statement']==sha(ROOT/'lean/upstream/170.lean.txt'),'pinned statement')
    require(shutil.disk_usage(work.parent).free>=36*2**30,'storage')
    work.mkdir(mode=0o700)
    shutil.copytree(REVIEW/'drivers',work,dirs_exist_ok=True)
    shutil.copyfile(ROOT/'checks/candidates/ReadPairs.expected',work/'companion/ReadPairs.expected')
    drivers={k:sha(work/k) for k in files(work)}
    for sub in ['home','tmp','evidence','project']:
        (work/sub).mkdir()
    ev=work/'evidence'
    project=work/'project'
    for k in ['lakefile.toml','lake-manifest.json','lean-toolchain']:
        source[k]=sha(ROOT/'lean'/k)
    for k in source:
        copy_to=project/k
        copy_to.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/'lean'/k,copy_to)
    verify_tree(project,source)
    shutil.copyfile(SPEC/'plan.json',ev/'plan.json')
    for name in ('headers','objects'):
        write(ev/(name+'.json'),read(SPEC/(name+'.json.gz')))
    shutil.copyfile(SPEC/'warnings.json',ev/'warnings.json')
    settings=dict(toolchain=str(toolchain),nanoda=str(nanoda),tools=tools,mode='clean',platform=target,
                  nanoda_sha256=kernel_info['binary'],nanoda_build=kernel_info,
                  started=datetime.now(timezone.utc).isoformat(),lean_library_sha256=library,
                  vendor=unpack(toolchain,cache,work),cache=str(cache),objects=OBJECTS,sources=SOURCES)
    write(ev/'settings.json',settings)
    write(ev/'check-sources.json',dict(plan=sha(ev/'plan.json'),files=drivers,
          settings=sha(ev/'settings.json'),headers=sha(ev/'headers.json'),
          objects=sha(ev/'objects.json'),warnings=sha(ev/'warnings.json')))
    print('Environment ready. No compiled project object present.',flush=True)
def main():
    os.umask(0o077)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('stage',choices=['fetch','distribution','setup','inventory'])
    ap.add_argument('--work',type=Path)
    ap.add_argument('--toolchain',type=Path)
    ap.add_argument('--nanoda',type=Path)
    ap.add_argument('--cache',type=Path)
    a=ap.parse_args()
    if a.stage=='distribution':
        target,tools,library=distribution(a.toolchain.resolve())
        print('LEAN DISTRIBUTION PASS',target,len(tools),'tools',library_record(target)['lib_lean_files'],'library files',library)
    elif a.stage=='fetch':
        fetch(a.cache.resolve())
    elif a.stage=='setup':
        setup(a.work.resolve(),a.toolchain.resolve(),a.nanoda.resolve(),a.cache.resolve())
    else:
        _,source,expected=spec()
        disk=a.work.resolve()
        s=read(disk/'evidence/settings.json')
        require(s['mode']=='clean','wrong stage')
        require(s['nanoda_build']==kernel.read(Path(s['nanoda'])),'Nanoda changed')
        target,tools,library=distribution(Path(s['toolchain']))
        require(target==s['platform'] and tools==s['tools'] and library==s['lean_library_sha256'],'toolchain changed')
        for k in ('lakefile.toml','lean-toolchain','lake-manifest.json'):
            require(sha(ROOT/'lean'/k)==sha(disk/'project'/k),k)
        for k in source:require(sha(disk/'project'/k)==source[k],k)
        rows,v=vendor_data()
        for row in rows:require(sha(Path(s['cache'])/row['name'])==row['sha'],row['name'])
        require(s['vendor']==verify_tree(disk/'vendor',{k:x[1] for k,x in v.items()}),'vendor changed')
        verify_tree(disk/'project/.lake/build/lib/lean',expected)
        print('Inventory matches',len(source),'sources,',len(expected),'objects,',len(v),'dependencies')
if __name__=='__main__':main()
