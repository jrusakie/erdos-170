"""Audit the recorded Linux inputs and receipts, without executing submitted drivers."""
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE/'project'
BASE = HERE/'baseline'
TARGET = 'Ruler170.WeightLimit'
ABI = '362d5db431b3dc9e0f202223112b1cc00e2e54e0892db50ce22734680f46411b'
PERMITTED = {'propext','Quot.sound','Classical.choice'}
PINS = json.loads((HERE/'digests.json').read_bytes())
D = PINS['baseline']
COUNT = 2744
CHECKER = '/srv/lean170/toolchain/bin/leanchecker'
def need(ok, what):
    if not ok:
        raise ValueError(what)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def sha(p):
    need(p.is_file() and not p.is_symlink(), str(p))
    return digest(p.read_bytes())
def read(name):
    return json.loads((BASE/name).read_bytes())
def lines(name):
    return list(map(json.loads,(BASE/name).read_bytes().splitlines()))
def source(n):
    return Path(n.replace('.','/')+'.lean')
def check_source(path, expected):
    need(sha(path)==expected, str(path))

def inventory():
    for k,h in D.items():
        if k!='plan.json':
            check_source(BASE/k,h)
    check_source(HERE/'plan.public.json',PINS['public_plan'])
    check_source(HERE/'receipts.json.gz',PINS['receipts'])
    check_source(HERE/'drivers/run/checks/roots.tsv',PINS['roots'])
    plan=json.loads((HERE/'plan.public.json').read_bytes())
    check_source(HERE.parent/'lean/upstream/170.lean.txt',plan['statement'])
    for k,h in read('linux-chain-inputs.json').items():
        check_source(HERE/'drivers'/k,h)
    need(read('cloud-build-pass.json')['inputs']==D['cloud-inputs.json'],'input lock')
    for k,h in read('cloud-inputs.json')['inputs'].items():
        if k.startswith('project/'):
            check_source(HERE/k,h)
    deps={}
    for k in ('ltars.json','vendor.json','distribution.json'):
        data=gzip.decompress((BASE/(k+'.gz')).read_bytes())
        need(digest(data)==read('cloud-inputs.json')['inputs']['evidence/'+k],k)
        deps[k]=json.loads(data)
    need(len(deps['ltars.json']['files'])==9117 and len(deps['vendor.json']['files'])==9117*5,'dependency inventory')
    need(deps['ltars.json']['commit']==plan['revisions']['mathlib'],'Mathlib archives')
    check_source(BASE/'check-sources.json',read('linux-gates-inputs.json')['files']['evidence/check-sources.json'])
    for k,h in read('check-sources.json')['files'].items():
        check_source(HERE/'drivers/run'/k,h)
    for k,h in read('check-sources.json')['work'].items():
        check_source(HERE/'drivers/sharp'/k,h)
    pkgs=read('dependencies.lock.json')['packages']
    need({p['name']:p['rev'] for p in pkgs}==plan['revisions'],'dependencies')
    names=plan['order']
    src=plan['sources']
    need(len(names)==len(src)==COUNT and set(src)==set(names),'scope')
    need(plan['roots']==[TARGET] and names[-1]==TARGET,'root')
    todo=[TARGET]
    reached=set()
    while todo:
        n=todo.pop()
        if n not in reached:
            reached.add(n)
            todo.extend(src[n]['own'])
    need(reached==set(src),'closure')
    need({p.relative_to(PROJECT) for p in PROJECT.rglob('*.lean')}=={source(n) for n in src},'source inventory')
    seen=set()
    for n in names:
        s=src[n]
        need(set(s['own'])=={m for m in s['imports'] if m in src} and set(s['own'])<=seen,n)
        check_source(PROJECT/source(n),s['source'])
        seen.add(n)
    data=''.join(f"{src[n]['source']}  {source(n)}\n" for n in sorted(names)).encode()
    need(digest(data)==plan['sha256']==ABI,'source digest')
    return plan

def prefix():
    parts=(BASE/'compiled.ndjson').read_bytes().splitlines(keepends=True)
    for count,h in [(539,'8f659a04519ba3173df401257730cf8edc9313e807164fdee74e6193d4a4ba50'),
                    (960,'9d36019c82576cfe89bd4e1bcae55354438628f99b1e361d6e43e637ebcce555')]:
        need(digest(b''.join(parts[:count]))==h,'build prefix')
    return {json.loads(v)['tag']:json.loads(v)['receipt'] for v in parts[:539]}

EARLY=prefix()
OLD='9d30383553b3f15e3aa519853061f45a7c3d114a55b5e6d49e42eef20e2776ff'
check_source(HERE/'drivers/first539/guard.py',OLD)
GUARD=read('linux-chain-inputs.json')['run/guard.py']
def check_receipt(rec, tag, sig, cmd, stdout=None):
    text=rec[tag+'.json']
    need(digest(text.encode())==sig,tag+' receipt')
    r=json.loads(text)
    need(r['exit']==0 and r['stop'] is None and r['argv'][5:]==cmd, tag+' command')
    need(r['supervisor']==(OLD if tag in EARLY and EARLY[tag]==sig else GUARD),tag+' supervisor')
    out=rec[tag+'.log']
    err=rec[tag+'.err']
    need(digest(out.encode())==r['stdout_sha'] and digest(err.encode())==r['stderr_sha'],tag+' log')
    need(err.count('LINUX_RUSAGE ')==1 and err.rstrip().endswith('status=0'),tag+' exit')
    if stdout is not None:
        need(out==stdout,tag+' replay')
    need(not any(x in out+err for x in ('sorryAx','uses \x60sorry\x60',"uses 'sorry'",'PANIC','error:','Lean.ofReduceBool','Lean.ofReduceNat')),tag+' diagnostic')
    return r

def module_scope(rows, key, src):
    need(len(rows)==len(src) and {r[key] for r in rows}==set(src),'missing or duplicated module')
def receipts(plan):
    src=plan['sources']
    b=read('cloud-build-pass.json')
    built=read('built.json')
    op=read('ordinary-pass.json')
    first=read('lin-verified.json')
    clean=read('clean.json')
    need(clean['compiled_inputs']==0 and not clean['entries'] and clean['tools']==b['tools'],'initial inventory')
    need(b['plan']==built['plan']==D['plan.json'] and b['build']==D['built.json']==op['proof'],'plan')
    need(b['ledger']==built['ledger']==D['compiled.ndjson'] and b['compiled']==built['compiled']==COUNT,'compilation')
    need(op['modules']==op['invocations']==op['checked']==COUNT and op['linux_only'],'ordinary count')
    need(op['ledger']==D['ordinary.ndjson'] and op['build']==D['cloud-build-pass.json'],'ordinary ledger')
    need(op['order']==D['order-451.json'] and op['checker']==b['tools']['leanchecker'],'checker')
    need(op['resolution']==op['selection']==D['resolution-pass.json'],'module lookup')
    need(op['driver']==read('linux-chain-inputs.json')['run/replay24.py'],'driver')
    records=json.loads(gzip.decompress((HERE/'receipts.json.gz').read_bytes()))
    need(len(records)==6*COUNT,'receipt files')
    compiled=lines('compiled.ndjson')
    ordinary=lines('ordinary.ndjson')
    module_scope(compiled,'name',src)
    module_scope(ordinary,'n',src)
    outputs={}
    times={}
    for row in compiled:
        n=row['name']
        path=source(n)
        need(row['src']==src[n]['source'] and row['tag']=='build/'+n,n)
        extra=['-Dpp.unicode.fun=true'] if n=='FormalConjecturesForMathlib.Computability.TuringMachine.Notation' else []
        cmd=['/srv/lean170/toolchain/bin/lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',*extra,
             '-o','.lake/build/lib/lean/'+str(path.with_suffix('.olean')),str(path)]
        r=check_receipt(records,row['tag'],row['receipt'],cmd)
        need(all(times[m]<=r['start']['utc'] for m in src[n]['own']),n+' order')
        times[n]=r['end']['utc']
        files=row['outputs']
        need(set(files)=={path.stem+ext for ext in ('.ir','.ir.sig','.olean','.olean.private','.olean.server')},n+' outputs')
        outputs.update({path.parent/k:v for k,v in files.items()})
    obj=digest(''.join(f'{outputs[k]}  {k}\n' for k in sorted(outputs)).encode())
    need(obj==first['combined_objects'] and first['sources_digest']==ABI,'output digest')
    need(len(outputs)==b['objects']==first['outputs']==13720,'object count')
    order=read('order-451.json')['order']
    need(len(order)==COUNT and set(order)==set(src),'order')
    for row in ordinary:
        n=row['n']
        need(1<=row['ordinal']<=COUNT and order[row['ordinal']-1]==n and row['replayed']==[n],n)
        need(row['tag']=='ordinary/'+n and row['driver']==op['driver'] and row['selection']==op['selection'] and row['build']==op['proof'],n)
        arg=n[:-2]+'«'+n[-2:]+'»' if n.endswith(('.2d','.3d')) else n
        r=check_receipt(records,row['tag'],row['sha'],[CHECKER,'-v',arg],'replaying '+arg+'\n')
        need(read('linux-gates-pass.json')['utc']<=r['start']['utc']<=r['end']['utc']<=op['utc'],n+' time')
    return obj

def axioms():
    g=read('linux-gates-pass.json')['evidence']
    names=[s.split('\t') for s in (HERE/'drivers/run/checks/roots.tsv').read_text().splitlines()]
    roots=read('gates/lin-axioms.roots.json')
    need(g['root_count']==len(names)==len(roots)==170 and sum(k!='def' for k,n in names)==113,'root count')
    need(set(roots)=={n for k,n in names} and all(set(v)<=PERMITTED for v in roots.values()),'axioms')
    need(g['roots']==D['gates/lin-axioms.roots.json'] and g['closures'][TARGET]==COUNT,'coverage')
    need((g['build'],g['ledger'],g['plan'])==(D['built.json'],D['compiled.ndjson'],D['plan.json']),'gates')
    proof=read('gates/lin-axioms.pass.json')
    need(proof['receipt']==D['gates/lin-axioms.json'] and proof['ledger']==g['ledger'],'axiom audit')
    r=read('gates/lin-axioms.json')
    need(r['exit']==0 and r['stop'] is None and r['stdout_sha']==D['gates/lin-axioms.log'] and r['stderr_sha']==D['gates/lin-axioms.err'],'axiom output')
    need({'extraAxiom','openHole','weaker','removed','MissingBlock.lean','Width.lean'}<=g['negative'].keys(),'controls')
    return len(roots)

def reject(fn):
    try:
        fn()
    except ValueError:
        return
    raise RuntimeError('invalid input accepted')

if __name__=='__main__':
    plan=inventory()
    obj=receipts(plan)
    roots=axioms()
    reject(lambda:check_source(PROJECT/source(TARGET),'0'*64))
    reject(lambda:module_scope(lines('ordinary.ndjson')[:-1],'n',plan['sources']))
    print('Recorded compilation and ordinary replay audited. This job does not rerun Lean.')
    print('Negative tests passed for a wrong source digest and a missing ordinary receipt.')
    print(json.dumps(dict(sources=ABI,objects=obj,modules=COUNT,outputs=13720,roots=roots,
        theorems=113,statement=plan['statement'],ordinary=D['ordinary-pass.json'],plan=D['plan.json'],
        manifest=sha(HERE/'digests.json')),indent=2))
