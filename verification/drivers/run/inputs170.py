"""Build inputs for the private Linux run. The old ledgers never count as a Linux pass."""
from guard import *
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
import tomllib
H=B.parent
cache=H/'cache'
V=B/'vendor'
U=B/'unpack'
paths=[OUT,T/'lib/lean',V]
anchors=B/'anchors'
pins={
E/'plan.json':'5b7c7e231df36616d1f39dcbb271a240b2383c768e68b0dd14b1a614b49a42e6',
E/'order-451.json':'2f09e7b0ce798b625f5bbb7ddda2902fafa111a955dbc1df429b8ead38a796f6',
E/'check-sources.json':'148986be1fcb32fb093b8f955913c5e185f815f6ea3051f457839bb81ddd26e7',
E/'dependencies.lock.json':'ea5a72e7a90e692d770b3e93dc3f2bef4c79307f5376cf47224652fd17c6a392',
E/'reviewed-warnings-01.json':'0ca089decd6836eeb302235bcf2ef71b4ad4ff296e8afbfc6fe6701499dbc8ea',
E/'notation-flag.json':'5322d8246ac9bc559f49f593655b2369d5908e0322fe2f98ccff2b7891394b1c',
P/'lean-toolchain':'582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
P/'lakefile.toml':'9f9735983ff4cf9e3e5d7ca33210d417f054190743e744705f544e0716f15027',
P/'lake-manifest.json':'fd842a619be0e333f6e8fac00ca0a11e77ad721d78afba015ac1ba8b66b92bee',
anchors/'vendor.json':'a7272ac9f8d53069ecc4413370e62dec28c11a0eed19191e41e5e45f680f6bc8',
anchors/'ltars.json':'ac93d00c55e862434fb053c3db86215702904de6548058bb2868fd3e30e0956e',
S/'focus_manifest.json':'a5a8046a4899523016038a5f14465865c2e90971fa35f153d653a77bc4feac81',
S/'route/wsave1.snapshot.json':'ed5d8a627e109734ae27fa4af96535c2a82036501e5c43ee5db7581916712f78'}
def pool(fn,items):
    with ThreadPoolExecutor(max_workers=capacity()) as p:return list(p.map(fn,items))
def sources():
    for path,sig in pins.items():need(path.resolve()==path and sha(path)==sig,('manifest',path,sha(path)))
    plan=get(E/'plan.json');order=plan['order'];src=plan['sources']
    need(len(order)==len(set(order))==2744 and set(src)==set(order)==set(get(E/'order-451.json')['order']),'scope')
    need(plan['roots']==['Ruler170.WeightLimit'] and sha(H/'upstream/170.lean')==plan['statement'],'theorem')
    need(plan['revisions']=={p['name']:p['rev'] for p in get(E/'dependencies.lock.json')['packages']},'package pins')
    seen=set()
    for n in order:
        d=src[n]
        need(set(d['own'])<=seen and set(d['own'])=={m for m in d['imports'] if m in src},('DAG',n))
        seen.add(n)
    seen=set();todo=[order[-1]]
    while todo:
        n=todo.pop()
        if n not in seen:seen.add(n);todo.extend(src[n]['own'])
    need(order[-1]==plan['roots'][0] and seen==set(src),'closure')
    def item(n):
        p=P/rel(n).with_suffix('.lean')
        need(p.resolve()==p and p.stat().st_size==src[n]['bytes'] and sha(p)==src[n]['source'],('source',n))
        return f"{src[n]['source']}  {rel(n)}.lean\n"
    digest=hashlib.sha256(''.join(pool(item,sorted(order))).encode()).hexdigest()
    need(digest==plan['sha256']=='362d5db431b3dc9e0f202223112b1cc00e2e54e0892db50ce22734680f46411b','aggregate')
    need({p for p in P.rglob('*.lean')}=={P/rel(n).with_suffix('.lean') for n in order},'sources inventory')
    need(not any(f.is_symlink() for f in P.rglob('*')),'symlink')
    check=get(E/'check-sources.json')
    for root,keys in ((B,'files'),(S,'work')):
        for f,h in check[keys].items():need(sha(root/f)==h,('control input',f))
    notation=get(E/'notation-flag.json')
    f=A/'.lake/packages/formal_conjectures/lakefile.toml'
    need(sha(f)==notation['digest'] and tomllib.loads(f.read_text())['leanOptions']['pp']['unicode']['fun'] is True,'FC settings')
    print(utc(),'SOURCE PASS',len(order),digest,flush=True)
    return plan
def inventory():
    def digest(f):return str(f.relative_to(T)),sha(f) if not f.is_symlink() else 'link '+os.readlink(f)
    return dict(pool(digest,sorted(f for f in T.rglob('*') if f.is_file() or f.is_symlink())))
def libs(index):
    rev=index['commit']
    need(rev=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842','Mathlib')
    def check(i):
        f=cache/i['name']
        need(f.resolve()==f and f.parent==cache and f.suffix=='.ltar' and f.stat().st_size==i['bytes'] and sha(f)==i['sha'],('ltar',f))
        with open(f,'rb') as r:header=r.read(768)
        trace=header[12:].split(b'\0')[0].decode()
        need(header[:4]==b'LTR3' and ('git=mathlib4@'+rev+'\0').encode() in header and
            trace==i['trace'] and trace.endswith('.trace') and '..' not in Path(trace).parts and not Path(trace).is_absolute(),('header',f))
        key=('mathlib/'+trace[2:] if trace.startswith('./') else trace.removeprefix('.lake/packages/'))[:-6]
        need(key==i['key'],f)
    items=index['files']
    need(len(items)==len({i['name'] for i in items})==len({i['key'] for i in items})==9117 and
        set(cache.iterdir())=={cache/i['name'] for i in items},'archive count')
    pool(check,items)
    print(utc(),'ARCHIVE PASS',len(items),flush=True)
    return items
def deploy():
    need(sys.platform=='linux' and platform.machine()=='x86_64' and os.geteuid()!=0,'target only')
    lock=(B/'building.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    base=host(True);need(not safe(base,base) and base['disk']>=32*G,base)
    for d in (B/'tmp',B/'home'):d.mkdir(exist_ok=True)
    need(not (P/'.lake').exists() and not any(p for p in P.rglob('*') if p.is_file() and p.suffix not in ('.lean','.toml','.json') and p.name!='lean-toolchain'),'prior binary')
    plan=sources()
    def initial(f,obj):
        if not f.exists():put(f,obj)
        else:need(get(f)==obj,('existing',f))
    tools={n:sha(BIN/n) for n in ('lean','lake','leanchecker','leanexport','nanoda_bin','leantar')}
    versions={n:sp.check_output([BIN/n,'--version'],cwd=P,env=env(),text=True).strip() for n in ('lean','lake')}
    need('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in versions['lean'] and '4.36.0' in versions['lake'],'toolchain version')
    initial(E/'distribution.json',inventory())
    if not (E/'clean.json').exists():
        put(E/'clean.json',dict(host=base,platform=platform.platform(),project=str(P),entries=[],compiled_inputs=0,
            tools=tools,versions=versions,main=sha(S/'focus_manifest.json'),weights=sha(S/'route/wsave1.snapshot.json'),
            distribution=sha(E/'distribution.json'),release='2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'))
    need(tools==get(E/'clean.json')['tools'],'unstable tools')
    idx=get(anchors/'ltars.json');items=libs(idx)
    idx.update(location=str(cache),leantar=tools['leantar'])
    initial(E/'ltars.json',idx)
    prior=get(anchors/'vendor.json')
    need(prior['archives']==sha(anchors/'ltars.json') and prior['revs']==plan['revisions'],'dependencies')
    expected=prior['files']
    need(len(expected)==9117*5 and not any('FormalConjectures' in f for f in expected),'vendor inputs')
    U.mkdir(exist_ok=True);V.mkdir(exist_ok=True)
    durations=[]
    for j in [0,*range(1,len(items),1024)]:
        batch=items[:1] if j==0 else items[j:j+1024]
        th=min(capacity(),len(batch))
        tag='ltar-'+str(j)
        cfg=E/(tag+'.input.json')
        initial(cfg,[str(cache/i['name']) for i in batch])
        receipt=E/(tag+'.json')
        cmd=[BIN/'leantar','--jobs',str(th),'-x','-j','-']
        if not receipt.exists():
            need(all(not (U/i['trace']).exists() for i in batch),'previous extraction')
            with cfg.open('rb') as data:
                run(tag,cmd,cwd=U,stdin=data,base=base,custom={'RAYON_NUM_THREADS':str(th)},seconds=90,rss=4*G)
        rr=get(receipt)
        need(rr['exit']==0 and not rr['stop'] and rr['argv']==PREFIX+list(map(str,cmd)) and rr['supervisor']==sha(B/'guard.py') and rr['stdout_sha']==sha(E/(tag+'.log')) and rr['stderr_sha']==sha(E/(tag+'.err')),tag)
        durations.append(rr['elapsed']);need(sum(durations)<810,'extraction budget')
        def one(i):
            pkg=i['key'].split('/')[0]
            for ext in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
                f=U/(i['trace'][:-6]+ext)
                path=Path(i['key']+ext).relative_to(pkg+'/.lake/build/lib/lean')
                dst=V/path
                source=f if f.exists() else dst
                need(source.is_file() and source.resolve()==source and expected[str(path)]==[pkg,sha(source),source.stat().st_size],('library',source))
                if source==f:
                    dst.parent.mkdir(exist_ok=True,parents=True)
                    need(not dst.exists(),dst)
                    f.rename(dst)
        pool(one,batch)
        print(utc(),'EXTRACT',j+len(batch),len(items),th,flush=True)
    need({str(f.relative_to(V)) for f in V.rglob('*') if f.is_file()}==set(expected),'vendor list')
    need(not safe(host(True),base) and base['disk']-host()['disk']<18*G,'extraction storage')
    for n,d in plan['sources'].items():
        f=rel(n).with_suffix('.olean')
        need(not (V/f).exists() and not (T/'lib/lean'/f).exists(),('shadow',n))
        for m in d['imports']:
            if m not in plan['sources']:
                k=rel(m).with_suffix('.olean')
                need((V/k).is_file() or (T/'lib/lean'/k).is_file(),('import',m))
    if not (E/'cache.json').exists():put(E/'cache.json',dict(seconds=sum(durations),ltars=sha(E/'ltars.json'),end=host(True),script=sha(__file__)))
    put(E/'vendor.json',dict(input_manifest=prior['input_manifest'],revs=plan['revisions'],files=expected,bytes=prior['bytes'],base=base,end=host(True),
        archives=sha(E/'ltars.json'),extraction=sha(E/'cache.json'),mathlib_origin=prior['mathlib_origin'],provenance=str(anchors/'vendor.json'),provenance_sha=sha(anchors/'vendor.json')))
    print(utc(),'VENDOR PASS',len(expected),flush=True)
if __name__=='__main__':deploy()
