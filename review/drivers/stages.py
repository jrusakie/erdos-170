"""One independent Lean compilation or kernel process per module.

Prerequisites are read from the frozen source manifest, never inferred from
timings. Parallelism affects scheduling only. The fresh pass is one invocation
at the common root and never uses an acceptance cache.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from collections import defaultdict, Counter
import heapq
from control import *
from resolution import view, argof, inventory, QUOTED, ROOTS_WITH_CHILDREN

ORDER = PLAN['order']
SRC = PLAN['sources']
REF = get(E/'objects.json')
NOTATION = 'FormalConjecturesForMathlib.Computability.TuringMachine.Notation'
WEIGHTS = get(B/'scheduling.json')
PLAN_COUNT = 2749
BUILD_ARGS = ['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
# glibc keeps the memory freed by each thread apart, and Lean starts a thread for
# every theorem. With one heap a compilation on Linux needs as much as on macOS.
HEAP = {'MALLOC_ARENA_MAX':'1'} if sys.platform=='linux' else {}
def manifest():
    need(len(ORDER)==len(set(ORDER))==PLAN_COUNT and set(ORDER)==SRC.keys()==REF.keys(),'source inventory')
    need(set(ROOTS_WITH_CHILDREN).issubset(ORDER),'parent modules')
    need(set(ORDER)==reach([ROOT],{n:SRC[n]['own'] for n in ORDER}),'root closure')
    names={str(rel(n))+'.lean' for n in ORDER}
    same(names,{str(f.relative_to(P)) for f in P.rglob('*.lean')},'project sources')
    for n in ORDER:
        same(SRC[n]['source'],sha(P/(str(rel(n))+'.lean')),n)
    data=get(E/'check-sources.json')
    for f in ('objects','warnings'):same(data[f],sha(E/(f+'.json')),f)
    confirm_inputs()
def cmd_for(n,stage):
    if stage=='build':
        extra=['-Dpp.unicode.fun=true'] if n==NOTATION else []
        return [BIN/'lean',*BUILD_ARGS,*extra,'-o',
                (OUT/rel(n).with_suffix('.olean')).relative_to(P),rel(n).with_suffix('.lean')]
    need(stage in ('ordinary','fresh'),'stage')
    if stage=='fresh':same(n,ROOT,'full closure')
    return [BIN/'leanchecker','-v',*(['--fresh'] if stage=='fresh' else []),argof(n)]
def inspect(n,stage):
    tag=stage+'/'+n
    rr=verify_receipt(tag)
    same(sha(B/'guard.py'),rr['supervisor'],'monitor')
    same(rr['argv'][5:],list(map(str,cmd_for(n,stage))),tag+' command')
    same(rr['cwd'],str(P),tag+' cwd')
    same(rr['environment'],env(view(n) if stage=='ordinary' else PATHS)|HEAP,tag+' environment')
    same(sha(P/rel(n).with_suffix('.lean')),SRC[n]['source'],tag+' source')
    same(parts(n),REF[n],tag+' objects')
    s=readlog(tag)
    err=log(tag,'err').read_text()
    clean_text(s+'\n'+err,tag,stage!='build')
    if stage=='build':
        if n.startswith('Ruler170.FocusRun'):
            rows=printed_axioms(s)
            need(rows and all(a==['propext'] for _,a in rows),('coefficient axiom',n,rows))
        else:
            printed_axioms(s)
        a=datetime.fromisoformat(rr['start']['utc']).timestamp()
        b=datetime.fromisoformat(rr['end']['utc']).timestamp()
        for name in REF[n]:
            f=OUT/rel(n).parent/name
            need(a-.01<=f.stat().st_mtime<=b+.01 and f.resolve()==f,('output time',n,name))
    else:
        same(s,'replaying '+argof(n)+(' with --fresh' if stage=='fresh' else '')+'\n',tag+' exact replay')
    return dict(name=n,src=SRC[n]['source'],outputs=REF[n],tag=tag,receipt=sha(log(tag,'json')),
                start=rr['start']['utc'],end=rr['end']['utc'],elapsed=rr['elapsed'],rss=rr['peak'],
                cpu_seconds=rr['cpu_seconds'],stdout=rr['stdout_sha'],stderr=rr['stderr_sha'])
def execute(n,stage):
    tag=stage+'/'+n
    building=stage=='build'
    fresh=stage=='fresh'
    same(parts(n),{} if building else REF[n],tag+' input')
    if building:(OUT/rel(n)).parent.mkdir(parents=True,exist_ok=True)
    same(SRC[n]['source'],sha(P/rel(n).with_suffix('.lean')),tag+' source')
    run(tag,cmd_for(n,stage),view(n) if stage=='ordinary' else PATHS,
        seconds=86400 if fresh else 1800,rss=23*G if fresh else 16*G,period=4 if fresh else 1.7,custom=HEAP)
    return inspect(n,stage)
def memory_cost(n,stage):
    return WEIGHTS[n][0 if stage=='build' else 1]*2**20
def schedule(stage,jobs,ledger):
    need(stage in ('build','ordinary') and 1<=jobs<=256,'scheduling arguments')
    need(not ledger.exists(),'reused ledger')
    edges={n:(set(SRC[n]['own']) if stage=='build' else set()) for n in ORDER}
    downstream=defaultdict(list)
    for n in ORDER:
        for dep in edges[n]:downstream[dep].append(n)
    priorities={}
    ready=[]
    for n in reversed(ORDER):
        priorities[n]=WEIGHTS[n][2 if stage=='build' else 3]+max([priorities[k] for k in downstream[n]] or [0])
        if not edges[n]:heapq.heappush(ready,(-priorities[n],n))
    pending={}
    completed={}
    t=time.monotonic()
    report=0
    with ThreadPoolExecutor(jobs) as pool:
        while ready or pending:
            obs=host()
            reserve=sum(memory_cost(n,stage) for n in pending.values())
            cap=min(int(WEIGHTS['_physical_fraction']*obs['limit']),obs['available']+reserve-3*G)
            postponed=[]
            while ready and len(pending)<jobs:
                pr,n=heapq.heappop(ready)
                w=memory_cost(n,stage)
                if pending and (obs['pressure']!=1 or obs['available']<3*G or reserve+w>cap):
                    postponed.append((pr,n))
                    if len(postponed)>=32 or obs['pressure']!=1 or obs['available']<3*G:break
                    continue
                need(not edges[n],('incomplete prerequisites',n))
                pending[pool.submit(execute,n,stage)]=n
                reserve+=w
            for item in postponed:heapq.heappush(ready,item)
            need(pending,'no runnable module')
            finished,_=wait(pending,timeout=10,return_when=FIRST_COMPLETED)
            for future in finished:
                n=pending.pop(future)
                value=future.result()
                need(n not in completed,'duplicate work')
                completed[n]=value
                note(ledger,value)
                for k in downstream[n]:
                    edges[k].remove(n)
                    if not edges[k]:heapq.heappush(ready,(-priorities[k],k))
            if len(completed)>=report or time.monotonic()-t>=60:
                print(utc(),stage,len(completed),'of',len(ORDER),'running',len(pending),
                      'available MiB',round(obs['available']/2**20),'pressure',obs['pressure'],flush=True)
                t=time.monotonic()
                report=len(completed)+50
    same(completed.keys(),set(ORDER),'coverage')
def check_ledger(stage,ledger):
    data=[json.loads(line) for line in ledger.read_bytes().splitlines()]
    names=[ROOT] if stage=='fresh' else ORDER
    same(Counter(row['name'] for row in data),Counter(names),'coverage '+stage)
    done={}
    warnings=[]
    for row in data:
        n=row['name']
        same(row,inspect(n,stage),('re-read',stage,n))
        if stage=='build':
            need(all(a in done and done[a]['end']<=row['start'] for a in SRC[n]['own']),('chronology',n))
            f=log(row['tag'])
            lines=f.read_text().splitlines()
            for i,line in enumerate(lines):
                if 'warning:' not in line:continue
                message=line.split('warning:',1)[1].strip() or lines[i+1].strip()
                warnings.append((f.name,line,message))
            need('warning:' not in log(row['tag'],'err').read_text(),('stderr',n))
        done[n]=row
    if stage=='build':
        same(Counter(warnings),Counter((f,s,d.strip()) for f,s,d in get(E/'warnings.json')),'reviewed diagnostics')
    return dict(stage=stage,mode=SCOPE['mode'],utc=utc(),checked=len(names),ledger=sha(ledger),
                plan=sha(E/'plan.json'),settings=sha(E/'settings.json'),reviewed_warnings=len(warnings),
                elapsed_sum=sum(v['elapsed'] for v in data),cpu_seconds=sum(v['cpu_seconds'] for v in data),
                maximum_rss=max(v['rss'] for v in data),started=min(v['start'] for v in data),
                ended=max(v['end'] for v in data))
def check_selection():
    r=get(E/'resolution-pass.json')
    for key,f in [('verifier',B/'companion/CheckResolution.lean'),('driver',B/'resolution.py'),
                  ('modules',E/'resolution.tsv'),('ledger',E/'compiled.ndjson'),
                  ('build',E/'built.json'),('tool',BIN/'leanchecker')]:
        same(r[key],sha(f),key)
    inv=(E/'resolution.tsv').read_text()
    same(inventory(),inv,'all search paths')
    same(set(r['trials']),set(QUOTED+ROOTS_WITH_CHILDREN),'critical modules')
    for n,v in r['trials'].items():
        same(v['selection'],[n],'selection')
        same(v['paths'],list(map(str,view(n))),'view')
        same(v['count'],len(inv.splitlines()),'resolution scope')
        rr=verify_receipt(v['tag'])
        same(v['sha'],sha(log(v['tag'],'json')),'selection receipt')
        same(rr['environment'],env(view(n)),'selection environment')
        same(unquote(readlog(v['tag'])).splitlines()[-3:],
             ['RESOLVED\t'+str(v['count']),'SELECT\t'+n,'SINGLE\t'+n],'selection result')
    return sha(E/'resolution-pass.json')
def main(stage,jobs='1'):
    lock=batchlock()
    need(SCOPE['mode']=='clean','only a clean reconstruction can be certified')
    manifest()
    if stage=='build':
        need(not (P/'.lake').exists(),'a build must start without project objects')
        OUT.mkdir(parents=True)
        ledger=E/'compiled.ndjson'
        schedule(stage,int(jobs),ledger)
        data=check_ledger(stage,ledger)
        data.update(compiled=len(ORDER),outputs=sum(len(REF[n]) for n in ORDER),
                    project_cache_restores=0,objects=SCOPE['objects'],sources=PLAN['sha256'])
        put(E/'built.json',data)
    elif stage in ('ordinary','fresh'):
        prerequisite()
        ledger=E/(stage+'.ndjson')
        resolution=check_selection()
        if stage=='ordinary':
            schedule(stage,int(jobs),ledger)
        else:
            prior=get(E/'ordinary-pass.json')
            same(prior['checked'],len(ORDER),'ordinary count')
            same(prior['ledger'],sha(E/'ordinary.ndjson'),'ordinary ledger')
            same(prior['build'],sha(E/'built.json'),'ordinary build')
            same(prior['resolution'],resolution,'ordinary selection')
            need(not ledger.exists(),'fresh record already present')
            note(ledger,execute(ROOT,'fresh'))
        data=check_ledger(stage,ledger)
        data.update(build=sha(E/'built.json'),resolution=resolution)
        if stage=='fresh':
            data.update(ordinary=sha(E/'ordinary-pass.json'),root=ROOT)
            need(data['started']>=get(E/'ordinary-pass.json')['utc'],'out of order')
        put(E/(stage+'-pass.json'),data)
    elif stage=='reread':
        prerequisite()
        check_selection()
        for k,f in [('build','compiled'),('ordinary','ordinary'),('fresh','fresh')]:
            data=check_ledger(k,E/(f+'.ndjson'))
            saved=get(E/('built.json' if k=='build' else k+'-pass.json'))
            need({a:v for a,v in data.items() if a!='utc'}.items()<=saved.items(),('changed ledger',k))
        put(E/'reread.json',dict(utc=utc(),build=sha(E/'built.json'),ordinary=sha(E/'ordinary-pass.json'),
                                  fresh=sha(E/'fresh-pass.json'),resolution=sha(E/'resolution-pass.json')))
    else:raise ValueError(stage)
    print('PASS',stage,flush=True)
if __name__=='__main__':main(*sys.argv[1:])
