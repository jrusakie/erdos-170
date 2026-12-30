"""Replay each Linux object exactly once and then replay the full root from an empty environment."""
from control import *
import official_grouped as origin
from dispatch170 import lease,work,verify,linefile,store
from inputs170 import pool
L=E/'ordinary.ndjson'
F=E/'fresh.ndjson'
FR=E/'fresh-pass.json'
OP=E/'ordinary-pass.json'
CLOUD=E/'cloud-build-pass.json'
GATE=E/'linux-gates-pass.json'
def verify_full(fresh_mode,execute=False):
    lock=lease();prerequisite()
    base=host(True);need(not safe(base,base),base)
    ck=sha(CLOUD);proof=sha(E/'built.json')
    g=get(GATE)
    same(g['evidence']['build'],proof,'same build')
    same(g['evidence']['ledger'],sha(E/'compiled.ndjson'),'same ledger')
    sel=origin.confirm_resolution(True)
    same(sel,g['evidence']['resolution'],'resolution')
    cfg=get(E/'order-451.json');order=cfg['order']
    same(sha(B/'official_grouped.py'),cfg['driver'],'order driver')
    same(list(origin.ordered_modules()),order,'original partition')
    same(len(order),2744,'scope')
    same(len(set(order)),len(order),'unique order')
    same(order[600],'Ruler170.FocusRunQ100P012','next new module')
    same(sha(BIN/'leanchecker'),get(CLOUD)['tools']['leanchecker'],'official checker')
    indices={n:i+1 for i,n in enumerate(order)}
    objects={i['name']:i['outputs'] for i in linefile(E/'compiled.ndjson')}
    same(set(objects),set(order),'all objects')
    limit=86400 if fresh_mode else 900
    mem=(24 if fresh_mode else 12)*G
    source=sha(__file__)
    last_ordinary=get(OP)['utc'] if fresh_mode else None
    def read(n,forward=False):
        if fresh_mode:need(n==ROOT and ROOT=='Ruler170.WeightLimit','full proof target')
        tag='official/fresh' if fresh_mode else 'ordinary/'+n
        cmd=origin.checker_command(n,fresh_mode)
        paths=PATHS if fresh_mode else origin.view(n)
        if forward:
            same(parts(n),objects[n],('changed before replay',n))
            run(tag,cmd,paths,seconds=limit,rss=mem,base=base,period=1 if fresh_mode else .75)
        r=verify(tag,cmd,paths,limit,mem)
        same(r,origin.inspect(tag,n,fresh_mode,[n]),tag)
        same(readlog(tag),'replaying '+origin.argof(n)+(' with --fresh' if fresh_mode else '')+'\n','literal output')
        same(log(tag,'err').read_text().count('LINUX_RUSAGE '),1,'GNU time measurement')
        need((last_ordinary or g['utc'])<=r['start']['utc']<=r['end']['utc'],('order',n))
        return dict(n=n,ordinal=indices[n],tag=tag,sha=sha(log(tag,'json')),build=proof,replayed=[n],
                    driver=source,selection=sel,elapsed=r['elapsed'],peak=r['peak'],start=r['start']['utc'],end=r['end']['utc'])
    if fresh_mode:
        old=get(OP)
        same(old['ledger'],sha(L),'ordinary ledger')
        same(old['build'],ck,'same build')
        same(old['checked'],2744,'ordinary singleton count')
        same(old['resolution'],sel,'selection')
        need(len(linefile(F))<=1,'repeated fresh')
        if not F.exists():
            need(execute and not FR.exists(),'missing fresh')
            item=read(ROOT,True)
            note(F,item)
        item=read(ROOT)
        same([item],linefile(F),'fresh replay')
        fields=dict(ordinary=sha(OP),target=ROOT,receipt=item['sha'],build=ck,ledger=sha(F),driver=source)
        if not FR.exists():
            need(execute,'missing pass')
            put(FR,dict(utc=utc(),**fields))
        val=get(FR);need(val.pop('utc')>=item['end'],'fresh stamp')
        same(val,fields,'fresh replay identity')
        print(utc(),'FRESH PASS',ROOT,item['elapsed'],item['peak'],flush=True)
        return
    prev=linefile(L)
    done={row['n'] for row in prev}
    need(len(done)==len(prev) and done<=set(order),'previous targets')
    if prev:same(pool(read,[row['n'] for row in prev]),prev,'resumed receipts')
    if len(done)!=2744:
        need(execute and not OP.exists(),'incomplete ordinary')
        # Submit the 2144 outstanding Mac targets first, then all 600 again for a homogeneous Linux record.
        queue=order[600:]+order[:600]
        def commit(item):
            note(L,item)
            if len(done)%64==0:print(utc(),'CHECKED',len(done)+1,item['ordinal'],item['n'],flush=True)
        work('ordinary',queue,dict.fromkeys(queue,()),dict.fromkeys(queue,0),done,lambda n:read(n,True),commit,base)
        prev=linefile(L)
        same(pool(read,[row['n'] for row in prev]),prev,'all Linux receipts')
    same(Counter(n for row in prev for n in row['replayed']),Counter(PLAN['order']),'ordinary coverage')
    same(sorted(x['ordinal'] for x in prev),list(range(1,2745)),'all positions')
    same({f.stem for f in (E/'ordinary').glob('*.json')},done,'all receipts')
    same(sel,origin.confirm_resolution(True),'selection after ordinary')
    fields=dict(ledger=sha(L),proof=proof,build=ck,checked=len(prev),modules=len(done),invocations=len(prev),
                driver=source,resolution=sel,selection=sel,order=sha(E/'order-451.json'),linux_only=True,checker=sha(BIN/'leanchecker'),
                cpu_seconds=sum(get(log(x['tag'],'json'))['cpu_seconds'] for x in prev),maxrss=max(x['peak'] for x in prev))
    if not OP.exists():
        need(execute,'missing pass')
        put(OP,dict(utc=utc(),**fields))
    val=get(OP);need(val.pop('utc')>=max(x['end'] for x in prev),'ordinary stamp')
    same(val,fields,'ordinary pass identity')
    print(utc(),'ORDINARY PASS',len(done),flush=True)
if __name__=='__main__':
    phase=sys.argv[1]
    need(phase in ('ordinary','fresh','reread'),'phase')
    if phase in ('ordinary','reread'):verify_full(False,phase=='ordinary')
    if phase in ('fresh','reread'):verify_full(True,phase=='fresh')
