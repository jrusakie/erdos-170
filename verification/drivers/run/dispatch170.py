"""Dependency-ready work on the critical path first, with private memory headroom."""
from guard import *
import heapq
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from collections import defaultdict
def linefile(f):
    return [json.loads(l) for l in f.read_text().splitlines()] if f.is_file() else []
def lease():
    lock=(B/'building.lock').open('a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    return lock
def store(f,data):
    if f.exists():need(data==get(f),('receipt mismatch',f))
    else:put(f,data)
@lru_cache(maxsize=1)
def prefix960():
    prefix539()
    check_transition()
    src=B/'snapshots/first960'
    need(sha(src/'compiled.ndjson')=='9d36019c82576cfe89bd4e1bcae55354438628f99b1e361d6e43e637ebcce555','ledger960')
    need(sha(src/'cloud-inputs.json')=='a988db91ac63a37ff31dee4a602bba9edfd7f404d86717f83b111cff719e1fd0','inputs960')
    need(sha(src/'linux-chain-inputs.json')=='c9c51351b33d7052eefdb8b7a3b0ae5914ee02ba4899e915178b383eba828573','chain960')
    data=get(src/'cloud-inputs.json')
    need(data['env']==env([OUT,T/'lib/lean',B/'vendor']),'prior environment 960')
    for origin,items in [(B,data['inputs']),(B.parent,get(src/'linux-chain-inputs.json'))]:
        for f,digest in items.items():
            prior=src/Path(f).name
            path=prior if prior.is_file() else origin/f
            need(sha(path)==digest,('prior input 960',f))
    raw=(src/'compiled.ndjson').read_bytes()
    with (E/'compiled.ndjson').open('rb') as current:need(current.read(len(raw))==raw,'compiled prefix consistency 960')
    rows={r['tag']:r['receipt'] for r in map(json.loads,raw.splitlines())}
    need(len(rows)==960,'960 checked receipts')
    return rows
def check_transition():
    snap=B/'snapshots/cap8'
    need(sha(snap/'transition.json')=='239325c012d50893c88b1ba2591f51cc126400d873b9023075d1848ec58dc648','scheduler provenance')
    migration=get(snap/'transition.json')
    for f,digest in migration['archive'].items():
        need(sha(snap/f)==digest,('previous configuration',f))
    for base,key in [(B,'cloud-inputs.json'),(B.parent,'linux-chain-inputs.json')]:
        meta=get(snap/key)
        values=meta['inputs'] if key=='cloud-inputs.json' else meta
        for f,digest in values.items():
            previous=snap/'before.py' if base/f==B/'dispatch170.py' else base/f
            need(sha(previous)==digest,('previous inputs',f))
    need(get(snap/'cloud-inputs.json')['env']==env([OUT,T/'lib/lean',B/'vendor']),'same build environment')
    prefix=(snap/'accepted.ndjson').read_bytes()
    need(len(prefix.splitlines())==migration['total'] and prefix.startswith((snap/'before.ndjson').read_bytes()),'previous build history')
    with (E/'compiled.ndjson').open('rb') as current:
        need(current.read(len(prefix))==prefix,'previous build ledger')
    for row in map(json.loads,prefix.splitlines()):
        need(sha(E/(row['tag']+'.json'))==row['receipt'],('receipt changed since handoff',row['tag']))
def build_budget(tag):
    prior=prefix960()
    if tag in prior:
        need(sha(E/(tag+'.json'))==prior[tag],('pinned 960 receipt',tag))
        return 300
    return 900 if tag.startswith('build/Ruler170.FocusRun') else 300
def work(stage,order,parents,priority,complete,fn,commit,base):
    slots=capacity()
    ready=[];waitfor={};children=defaultdict(list);idx={n:i for i,n in enumerate(order)}
    def push(n):heapq.heappush(ready,(-priority[n],idx[n],n))
    for n in order:
        missing=set(parents[n])-complete
        if n in complete:need(not missing,('resume precedes dependency',n));continue
        for p in missing:children[p].append(n)
        waitfor[n]=len(missing)
        if not missing:push(n)
    costs={r['name']:r for r in linefile(B/'anchors/compiled.ndjson')}
    # Keep the ordinary checker on the previously audited 16-slot policy.
    # Shared read-only mappings of Lean/Mathlib are counted once by the cgroup.
    def heavy(n):return n.startswith('Ruler170.FocusRun')
    nheavy=sum(1 for n in order if n not in complete and heavy(n)) if stage=='compile' else 0
    def reserve(n):
        info=costs[n]
        if stage=='ordinary':
            return 1.65 if heavy(n) else 1.30
        if heavy(n):
            return min(5.85,2.25+.046*info['elapsed'])-.55
        if nheavy:
            return 1.05 if info['elapsed']<=8 else 2.45
        return 2.45 if info['rss']>2.65*G or info['elapsed']>8 else 1.35
    def ceiling():
        if nheavy:return min(slots,8)
        return slots
    flights={};fail=[];last=0;start=time.monotonic();start_count=len(complete);high=0
    ramp=1 if stage=='compile' and not complete else min(slots,4)
    if nheavy:ramp=min(6,slots)
    def log(h):
        nonlocal last
        last=time.monotonic()
        msg=dict(stage=stage,time=utc(),ok=len(complete),total=len(order),ready=len(ready),workers=len(flights),max_workers=slots,
            peak_workers=high,host=h,policy="cap8",phase_cap=ceiling(),heavy_left=nheavy,
            reserved_gib=round(sum(reserve(n) for n in flights.values()),3),elapsed=round(last-start,1),start_count=start_count,running=list(flights.values()))
        note(E/'scheduler.ndjson',msg)
        print(msg['time'],stage,msg['ok'],'/',msg['total'],'active',len(flights),'pending',len(ready),'available GiB',round(h['available']/G,1),flush=True)
    with ThreadPoolExecutor(max_workers=slots) as pool:
        while ready or flights:
            h=host(True)
            danger=safe(h,base)
            if danger and not fail:fail.append(('resource',danger))
            # Mathlib is mapped read-only by multiple workers. Bound new admissions by actual available memory.
            room=max(0,(h['available']-4*G)//(1536*1024**2))
            if h['psi']>.25 and h['available']<12*G:room=0
            if h['available']<6*G:room=0
            if nheavy and time.monotonic()-start>=6 and h['available']>12*G and h['psi']<=.25:
                ramp=max(ramp,ceiling())
            limit=min(ceiling(),ramp,len(flights)+room)
            deferred=[]
            allocated=sum(reserve(n) for n in flights.values())
            # Re-evaluate the live memory constraint on every scheduling cycle.
            # In particular don't fill newly available slots under real pressure.
            budget=min(23.4,h['limit']/G-5.5)
            if nheavy:
                budget=min(budget,allocated+max(0,h['available']/G-5.5))
            while ready and not fail and len(flights)<limit:
                item=heapq.heappop(ready);n=item[2]
                if allocated+reserve(n)>budget:
                    deferred.append(item)
                    continue
                allocated+=reserve(n)
                need(n not in complete and not waitfor[n],n)
                flights[pool.submit(fn,n)]=n
                high=max(high,len(flights))
            for item in deferred:heapq.heappush(ready,item)
            if time.monotonic()-last>=30 or (ramp<=4 and len(complete)<=3):log(h)
            if not flights:
                if fail:break
                raise RuntimeError(('insufficient startup headroom',h))
            finished,_=wait(flights,timeout=2,return_when=FIRST_COMPLETED)
            for future in sorted(finished,key=lambda f:idx[flights[f]]):
                n=flights.pop(future)
                try:
                    row=future.result()
                    commit(row)
                except Exception as exc:
                    fail.append((n,repr(exc)[:650]))
                    print(utc(),'STOP AFTER DRAIN',fail[-1],flush=True);continue
                complete.add(n)
                if stage=='compile' and heavy(n):nheavy-=1
                for child in children[n]:
                    waitfor[child]-=1
                    if not waitfor[child]:push(child)
                if ramp<slots and h['available']>9*G:ramp=min(slots,max(4,ramp*2))
    log(host(True))
    if fail:raise RuntimeError(('failed',stage,fail))
    need(nheavy==0 and complete==set(order),('unresolved',stage,len(complete),len(order)))
def verify(tag,cmd,paths,seconds,rss):
    stem=str(E/tag)
    r=get(stem+'.json')
    need(r['exit']==0 and r['stop'] is None and r['supervisor']==expected_guard(tag) and r['argv']==PREFIX+list(map(str,cmd)) and
         r['environment']==env(paths) and r['cwd']==str(P) and 0<r['peak']<=r['rss_limit']==rss and 0<r['elapsed']<=r['seconds_limit']==seconds,
         ('receipt',tag))
    need(sha(stem+'.log')==r['stdout_sha'] and sha(stem+'.err')==r['stderr_sha'],('output',tag))
    return r
