from inputs170 import *
from dispatch170 import prefix960,build_budget,lease,work,verify,linefile,store
def checkpath():
    val=sp.check_output([BIN/'lake','env','/usr/bin/printenv','LEAN_PATH'],cwd=P,env=env([V]),text=True).strip()
    need(val==env(paths)['LEAN_PATH'] and all(p.resolve()==p for p in paths),('path',val))
def command(n):
    k=get(E/'notation-flag.json')
    flags=[k['flag']] if n==k['name'] else []
    return [BIN/'lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',*flags,'-o',
            (OUT/rel(n).with_suffix('.olean')).relative_to(P),rel(n).with_suffix('.lean')]
def build():
    lock=lease()
    base=host(True)
    need(not safe(base,base),base)
    prefix960()
    plan=sources();order=plan['order'];src=plan['sources']
    clean=get(E/'clean.json');tools=clean['tools']
    need(all(sha(BIN/n)==v for n,v in tools.items()),'tools')
    need(clean['distribution']==sha(E/'distribution.json'),'distribution inventory')
    v=get(E/'vendor.json')
    need(v['input_manifest']==clean['main'] and v['archives']==sha(E/'ltars.json') and
         v['extraction']==sha(E/'cache.json') and v['files']==get(anchors/'vendor.json')['files'],'vendored dependency provenance')
    need(order[0]=='Ruler170.FocusCode' and not src[order[0]]['own'],'pilot')
    checkpath()
    initial={str(f.relative_to(B)):sha(f) for f in [B/'guard.py',B/'build170.py',B/'inputs170.py',B/'dispatch170.py',B/'linux_workers.py',
        *[E/(k+'.json') for k in ('distribution','clean','plan','dependencies.lock','notation-flag','vendor','ltars','cache')],P/'lakefile.toml',P/'lean-toolchain',P/'lake-manifest.json']}
    store(E/'cloud-inputs.json',dict(inputs=initial,env=env(paths)))
    ledger=E/'compiled.ndjson'
    prev=linefile(ledger)
    def one(n,existing=False):
        tag='build/'+n
        cmd=command(n)
        before=src[n]['source']
        out=OUT/rel(n).with_suffix('.olean')
        need(sha(P/cmd[-1])==before,('input',n))
        if not existing:
            need(not parts(n),('output already present',n))
            out.parent.mkdir(parents=True,exist_ok=True)
            run(tag,cmd,paths,base=base,seconds=build_budget(tag),rss=10*G)
        r=verify(tag,cmd,paths,build_budget(tag),10*G)
        f=str(E/tag)
        logs=Path(f+'.log').read_bytes()+Path(f+'.err').read_bytes()
        files=parts(n)
        need(not any(s in logs for s in (b'sorryAx',b'uses \x60sorry\x60',b"uses 'sorry'",b'PANIC',b'error:',b'Lean.ofReduceBool',b'Lean.ofReduceNat')) and
             len(files)==5 and out.is_file() and sha(P/cmd[-1])==before,('compile integrity',n))
        return dict(name=n,src=before,tag=tag,receipt=sha(f+'.json'),outputs=files,elapsed=r['elapsed'],rss=r['peak'],end=r['end']['utc'])
    done=set();outputs=set()
    def register(row):
        n=row['name'];need(n not in done and set(src[n]['own'])<=done,('build order',n))
        outputs.update(OUT/rel(n).parent/k for k in row['outputs'])
    for item in prev:
        n=item['name']
        need(item==one(n,True),('prior receipt',n))
        register(item);done.add(n)
    need({f for f in OUT.rglob('*') if f.is_file()}==outputs,'unexpected pre-existing output')
    need(not any(p.is_symlink() for p in P.rglob('*')),'symbolic link')
    def commit(item):
        register(item);note(ledger,item)
        if len(done)%32==0 or len(done)<4:
            print(utc(),'BUILT',len(done)+1,item['name'],round(item['elapsed'],2),item['rss'],flush=True)
    historic={r['name']:r['elapsed'] for r in linefile(anchors/'compiled.ndjson')}
    score={n:0 for n in order}
    for n in reversed(order):
        score[n]+=max(.05,historic.get(n,1))
        for p in src[n]['own']:score[p]=max(score[p],score[n])
    score[order[0]]=max(score.values())+1
    work('compile',order,{n:src[n]['own'] for n in order},score,done,one,commit,base)
    need(all(sha(B/f)==h for f,h in initial.items()),'changed inputs')
    checkpath()
    need({p for p in OUT.rglob('*') if p.is_file()}==outputs and len(outputs)==5*len(order),'all objects')
    rows=linefile(ledger)
    need(len(rows)==len(done)==2744 and {r['name'] for r in rows}==done and all(pool(lambda r:r==one(r['name'],True),rows)),'revalidated builds')
    need(get(E/'distribution.json')==inventory(),'toolchain changed')
    need(not safe(host(True),base),'unsafe at end')
    store(E/'built.json',dict(compiled=len(done),ledger=sha(ledger),plan=sha(E/'plan.json')))
    store(E/'cloud-build-pass.json',dict(**get(E/'built.json'),build=sha(E/'built.json'),tools=tools,distribution=sha(E/'distribution.json'),
        inputs=sha(E/'cloud-inputs.json'),objects=len(outputs),vendor=sha(E/'vendor.json'),commit='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'))
    print(utc(),'LINUX BUILD PASS',len(done),flush=True)
if __name__=='__main__':build()
