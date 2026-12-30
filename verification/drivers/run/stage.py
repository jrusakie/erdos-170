"""Reconcile the current mathematical sources and import edges. No project artifact input."""
from guard import *
from collections import Counter
import ctypes
H=get(E/'clean.json')
M=S/'focus_manifest.json'
W=S/'route/wsave1.snapshot.json'
need(sha(M)==H['main'] and sha(W)==H['weights'],'lock')
m,w=get(M),get(W)
need(len(m['modules'])==2406 and len(w['modules'])==13 and not m['modules'].keys()&w['modules'].keys(),'shape')
need(sha(A/'checks/recovered.sha256')==m['checks'],'recovered manifest')
listed={f:h for h,f in (ln.split() for ln in (A/'checks/recovered.sha256').read_text().splitlines())}
need(listed=={d['src']:d['sha'] for d in m['external'].values() if d['src'].startswith('recovered/')},'recovered mapping')
pkgs=A/'.lake/packages'
fc=pkgs/'formal_conjectures'
lock=get(A/'lake-manifest.json')
revs={}
for pkg in lock['packages']:
    n=pkg['name'];gitdir=pkgs/n
    actual=query(['/usr/bin/git','-C',str(gitdir),'rev-parse','HEAD'])
    need(pkg['rev']==actual==m['revisions'].get(n,actual),('pin',n))
    revs[n]=actual
def exact(src,dst,h):
    need(src.is_file() and not src.is_symlink() and sha(src)==h,('source hash',src))
    dst.parent.mkdir(parents=True,exist_ok=True)
    if not dst.exists():
        with dst.open('xb') as f,src.open('rb') as g: shutil.copyfileobj(g,f,length=2**20)
    need(dst.resolve()==dst and sha(dst)==h and not dst.samefile(src),('target',dst))
def git_exact(relname):
    return query(['/usr/bin/git','-C',str(fc),'rev-parse','HEAD:'+str(relname)])==query(['/usr/bin/git','-C',str(fc),'hash-object','--no-filters',str(relname)])
exact(A/'lake-manifest.json',E/'dependencies.lock.json',sha(A/'lake-manifest.json'))
exact(A/'lean-toolchain',P/'lean-toolchain',sha(A/'lean-toolchain'))
need((P/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0','toolchain')
for t in (A/'licenses').glob('*'):exact(t,B/'attribution'/t.name,sha(t))
exact(A/'NOTICE.md',B/'attribution'/'NOTICE-origin.md',sha(A/'NOTICE.md'))
fcu='FormalConjecturesUtil'
official=B.parents[2]/'fuentes/formal/170.lean'
fcq=Path('FormalConjectures/ErdosProblems/170.lean')
need(git_exact(fcq) and sha(fc/fcq)==m['official'],'statement mismatch')
exact(official,B/'checks/work/sharp/route/statement'/fcq,m['official'])
for f,h in m['controls'].items():
    if f.startswith('lean/') or f=='focus_targets.tsv':
        exact(S/f,B/'checks'/f,h)
exact(S/'weight_targets.txt',B/'checks/weight_targets.txt',w['spec'])
exact(A/'checks/recovered.sha256',B/'checks/work/ship/Erdos170-3.1.0/lean/checks/recovered.sha256',m['checks'])
# No .olean or .ilean anywhere among these reference inputs.
need(not any(t.suffix in ('.olean','.ilean') for t in (B/'checks').rglob('*')),'proof control contamination')
imports=re.compile(rb'^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z_][^\s]*)',re.M)
sources={}
def add(n,src,h,kind):
    path=rel(n).with_suffix('.lean')
    exact(src,P/path,h)
    raw=(P/path).read_bytes()
    deps=[k.decode().replace('«2d»','2d').replace('«3d»','3d') for k in imports.findall(raw)]
    sources[n]=dict(origin=str(src),source=h,bytes=len(raw),kind=kind,imports=deps)
for k,v in m['external'].items():
    add(k,A/v['src'],v['sha'],'fc' if k==fcu else 'transfer')
def util(n):
    path=rel(n).with_suffix('.lean')
    need(git_exact(path),('FC source',n))
    if n not in sources:add(n,fc/path,sha(fc/path),'fc-support')
    for k in sources[n]['imports']:
        if k.startswith(fcu+'.') and k not in sources:util(k)
util(fcu)
# All FC modules come from their pinned sources, including the 285 ForMathlib ones.
for name in sorted([fc/'FormalConjecturesForMathlib.lean',*(fc/'FormalConjecturesForMathlib').rglob('*.lean')]):
    path=name.relative_to(fc)
    need(git_exact(path),('FC source differs',path))
    n='.'.join(path.with_suffix('').parts)
    add(n,name,sha(name),'fc-library')
need(sum(d['kind']=='fc-library' for d in sources.values())==285,'FC source count')
for group,kind in ((m['modules'],'sharp'),(w['modules'],'arithmetic')):
    for k,v in group.items():
        add('Ruler170.'+k,S/'lean/Ruler170'/(k+'.lean'),v['source'],kind)
print('SOURCE SHA256 OK',len(sources),Counter(v['kind'] for v in sources.values()),flush=True)
for n,d in sources.items():
    deps=[k for k in d['imports'] if k in sources]
    d['own']=deps
    if n in m['headers']:
        need(set(m['headers'][n])=={k for k in deps if k in m['headers']},('imports',n,deps,m['headers'][n]))
    if n.startswith('Ruler170.'):
        mod=n[9:];val=(w['modules'] if mod in w['modules'] else m['modules'])[mod]
        need([k[9:] for k in deps if k.startswith('Ruler170.')]==val['deps'],('edges',n,deps,val['deps']))
    for k in d['imports']:
        if k.startswith(('Ruler170.','SparseRulers.','FormalConjecturesUtil.','FormalConjecturesForMathlib')):need(k in sources,('missing source',n,k))
order=[];seen=set();stack=set()
def visit(n):
    if n in seen:return
    need(n not in stack,('cycle',n))
    stack.add(n)
    for k in sources[n]['own']:visit(k)
    stack.remove(n);seen.add(n);order.append(n)
visit('Ruler170.WeightLimit')
need(seen==sources.keys(),('unreachable',set(sources)-seen))
order.clear();seen.clear()
for k in ('FocusCode','Algorithm','FastSigns','WeightRule','FocusDetermination','FocusQuestion','WeightLimit'):visit('Ruler170.'+k)
need(len(order)==len(sources),'traversal')
agg=hashlib.sha256(''.join(f"{sources[n]['source']}  {rel(n)}.lean\n" for n in sorted(sources)).encode()).hexdigest()
plan=dict(roots=['Ruler170.WeightLimit'],order=order,sources=sources,sha256=agg,revisions=revs,statement=m['official'])
if not (E/'plan.json').exists():put(E/'plan.json',plan)
need(get(E/'plan.json')==plan,'stable plan')
print('ORDER',[(i,k) for i,k in enumerate(order,1) if k.split('.')[-1] in ('Algorithm','FastSigns','WeightRule','FocusDetermination','FocusQuestion','WeightLimit')],agg,flush=True)
# Lean takes its external dependencies only from this private allowlist. No source project path.
V=B/'vendor'
V.mkdir(exist_ok=True)
untar=get(E/'cache.json')
archive_list=get(E/'ltars.json')
need(sha(E/'ltars.json')==untar['ltars'] and sha(B/'cache.py')==untar['script'],'cache extraction record')
traces={v['key']:v['trace'][:-6] for v in archive_list['files']}
allowed={'Mathlib','Batteries','Aesop','ImportGraph','LeanSearchClient','Plausible','ProofWidgets','Qq'}
libfiles={};sizes=Counter()
copier=ctypes.CDLL(None,use_errno=True).clonefile
copier.argtypes=[ctypes.c_char_p,ctypes.c_char_p,ctypes.c_uint]
copier.restype=ctypes.c_int
base=host(True)
need(not safe(base,H['host']),'resource change before external copy')
for name,(h,size,*_) in m['libraries'].items():
    package=name.split('/')[0]
    dest=Path(name).relative_to(package+'/.lake/build/lib/lean')
    top=dest.parts[0].split('.')[0]
    if package=='formal_conjectures' or top=='Cache':continue
    need(top in allowed and package in revs and '..' not in dest.parts and str(dest) not in libfiles,('package',name))
    stem=next(name[:-len(e)] for e in ('.olean.private','.olean.server','.olean','.ir.sig','.ir') if name.endswith(e))
    src=B/'unpack'/(traces[stem]+name[len(stem):]);dst=V/dest
    need(src.resolve()==src and src.stat().st_size==size,('external input',src))
    if not dst.exists():
        dst.parent.mkdir(exist_ok=True,parents=True)
        if copier(os.fsencode(src),os.fsencode(dst),0)!=0:
            with src.open('rb') as a,dst.open('xb') as b:shutil.copyfileobj(a,b)
    need(not dst.samefile(src) and not dst.is_symlink() and sha(dst)==h,('external digest',dst))
    libfiles[str(dest)]=[package,h,size];sizes[package]+=size
    if len(libfiles)%1000==0:
        snap=host(len(libfiles)%10000==0)
        need(not safe(snap,base),('external guard',snap))
        if len(libfiles)%10000==0:print('PINNED',len(libfiles),flush=True)
need(len(libfiles)==9117*5 and len(traces)==9117 and not any('FormalConjectures' in f for f in libfiles),'noncache inputs')
need({str(f.relative_to(V)) for f in V.rglob('*') if f.is_file()}==set(libfiles),'extraneous dependency file')
for n,d in sources.items():
    for k in d['imports']:
        if k in sources:continue
        f=rel(k).with_suffix('.olean')
        need((V/f).is_file() or (T/'lib/lean'/f).is_file(),('unresolved external',n,k))
for n in sources:
    f=rel(n).with_suffix('.olean')
    need(not (V/f).exists() and not (T/'lib/lean'/f).exists(),('shadow',n))
need({str(k.relative_to(P)) for k in P.rglob('*.lean')}=={str(rel(n))+'.lean' for n in sources},'source extras')
need(set(t.name for t in OUT.rglob('*') if t.is_file())==set(parts('Ruler170.FocusCode')),'preexisting artifacts')
put(E/'vendor.json',dict(input_manifest=H['main'],revs=revs,files=libfiles,bytes=sizes,base=base,end=host(True),
   archives=sha(E/'ltars.json'),extraction=sha(E/'cache.json'),mathlib_origin='https://cache.mathlib.org/mathlib4-master',provenance=str(B.parent/'ship-run/reports/lean/prepare.log'),
   provenance_sha=sha(B.parent/'ship-run/reports/lean/prepare.log')))
print('EXTERNALS',len(libfiles),sum(sizes.values()),flush=True)
