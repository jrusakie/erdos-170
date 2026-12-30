"""One standard fresh replay. Temporarily halt only its own new process group on pressure.
The clock includes all idle time. No PID from a previous run can be supplied here."""
from official_grouped import *
import official_grouped as ordinary
SEC=43200
CAP=16*G
HOLD_LIMIT=210
COOL=30
EXCLUDED=frozenset((19682,19695,19696))

def resource(h,start,elapsed,rss,held_time):
    if h['swapouts']>start['swapouts']:return 'swapouts'
    if not h.get('tempok',True):return 'thermal'
    if h['disk']<12*G:return 'disk'
    if elapsed>SEC:return 'time'
    if rss>CAP:return 'rss'
    if h['pressure']==1:
        if held_time is not None and held_time>HOLD_LIMIT:return 'cooling deadline'
        return 'ready'
    if h['pressure']!=2:return 'pressure'
    if h['available']<3*G:return 'pressure and low reserve'
    if held_time is not None and held_time>HOLD_LIMIT:return 'persistent pressure'
    return 'hold'

def family(p):
    rows=query(['/bin/ps','-A','-o','pgid=,pid=,ppid=,rss=,pcpu=,state=,comm='])
    return [v for line in rows.splitlines() if len(v:=line.split(None,6))==7 and int(v[0])==p.pid]

def private_group(p):
    # p is the direct child started here with setsid, never a PID read from a record.
    if p.poll() is not None:return False
    need(p.pid>1 and p.pid not in EXCLUDED and p.pid!=os.getpgrp(),'new session')
    try:
        need(os.getpgid(p.pid)==p.pid==os.getsid(p.pid),'not our private session')
    except ProcessLookupError:return False
    return True

def execute(tag,n):
    need(n==ROOT and n=='Ruler170.WeightLimit','full proof root')
    cmd=checker_command(n,True)
    same(cmd,[BIN/'leanchecker','-v','--fresh',ROOT],'explicit single target')
    ar=['/usr/bin/time','-l','/usr/bin/nice','-n','19',*map(str,cmd)]
    settings=env(PATHS)
    paths=[log(tag,k) for k in ('log','err','json','events')]
    for f in paths:need(not f.exists(),('existing tag',f))
    out,err,receipt,events=paths
    out.parent.mkdir(exist_ok=True)
    init=host(True);need(not safe(init,init),('unsafe start',init))
    start=time.monotonic();paused=None;last_clear=None;stopped=False;total_held=0.
    peak=0;count=0;cpu=0.;last=0.;minimum=init['available'];stop=None
    def mark(action,h,rss,secs,**extra):
        note(events,dict(action=action,host=h,rss=rss,elapsed=secs,**extra))
    with out.open('xb') as f,err.open('xb') as g:
        p=sp.Popen(ar,env=settings,cwd=P,stdin=sp.DEVNULL,stdout=f,stderr=g,start_new_session=True)
        try:
            need(private_group(p),'not a new child')
            mark('start',init,0,0.,pgid=p.pid,owner=os.getpid())
            while p.poll() is None:
                try:p.wait(timeout=2 if paused is not None else 1);break
                except sp.TimeoutExpired:pass
                h=host(paused is not None or count%8==0);count+=1
                rows=family(p)
                if p.poll() is not None:break
                if not rows:stop='cannot measure';break
                live=sum(int(v[3])*1024 for v in rows)
                peak=max(peak,live);minimum=min(minimum,h['available'])
                cpu=max(cpu,sum(float(v[4]) for v in rows))
                elapsed=time.monotonic()-start
                state=resource(h,init,elapsed,live,elapsed-paused if paused is not None else None)
                if state not in ('hold','ready'):
                    stop=state;mark('stop',h,live,elapsed,why=stop);break
                if state=='hold' and paused is None:
                    if not private_group(p):break
                    need(all(int(r[1]) not in EXCLUDED for r in rows),'unexpected group')
                    parent=[x for x in rows if int(x[1])==p.pid and int(x[2])==os.getpid()]
                    child=[x for x in rows if int(x[2])==p.pid and Path(x[6]).name=='leanchecker']
                    if len(parent)!=1 or len(child)!=1 or len(rows)!=2:
                        stop='unexpected family';break
                    os.killpg(p.pid,signal.SIGSTOP)
                    stopped=True;paused=elapsed;last_clear=None
                    mark('hold',h,live,elapsed,family=rows)
                    continue
                if paused is not None:
                    if not all(x[5].startswith('T') for x in rows):stop='not stopped';break
                    mark('idle',h,live,elapsed,states=[v[5] for v in rows])
                    if state=='hold':last_clear=None
                    elif last_clear is None:last_clear=elapsed
                    elif elapsed-last_clear>=COOL:
                        if not private_group(p):break
                        os.killpg(p.pid,signal.SIGCONT)
                        stopped=False;total_held+=elapsed-paused;paused=None
                        mark('continue',h,live,elapsed,clear=elapsed-last_clear)
                    continue
                if elapsed-last>=60:
                    mark('active',h,live,elapsed,peak=peak);last=elapsed
        except BaseException as e:
            stop='supervisor '+repr(e)
            if isinstance(e,(KeyboardInterrupt,SystemExit)):raise
        finally:
            if p.poll() is None and private_group(p):
                try:os.killpg(p.pid,signal.SIGKILL if stopped else signal.SIGTERM)
                except ProcessLookupError:pass
            p.wait()
    dur=time.monotonic()-start
    end=host(True)
    stat=err.read_text(errors='replace')
    v=re.search(r'(\d+)\s+maximum resident set size',stat)
    peak=max(peak,int(v[1]) if v else 0)
    stop=stop or safe(end,init) or ('time' if dur>SEC else 'rss' if peak>CAP else None)
    if paused is not None:stop=stop or 'incomplete hold'
    mark('end',end,peak,dur,exit=p.returncode,stop=stop)
    put(receipt,dict(start=init,end=end,argv=ar,cwd=str(P),environment=settings,seconds_limit=SEC,rss_limit=CAP,
        supervisor=sha(__file__),common=sha(B/'guard.py'),events=sha(events),elapsed=dur,held=total_held,exit=p.returncode,
        peak=peak,min_available=minimum,samples=count,sampled_cpu=cpu,stop=stop,stdout_sha=sha(out),stderr_sha=sha(err),pid=p.pid))
    need(not stop and p.returncode==0 and v,(tag,stop,p.returncode,stat[-550:]))

def verify_one(tag,n):
    rr=inspect(tag,n,True,[n])
    same(readlog(tag),'replaying '+n+' with --fresh\n','fresh output')
    same(rr['supervisor'],sha(__file__),'new supervisor')
    same(rr['common'],sha(B/'guard.py'),'guard')
    history=log(tag,'events')
    same(rr['events'],sha(history),'monitor')
    rows=[json.loads(line) for line in history.read_text().splitlines()]
    need(rows[0]['action']=='start' and rows[-1]['action']=='end' and rows[0]['pgid']==rr['pid'] and
         rr['pid'] not in EXCLUDED,'private invocation')
    held=None;total=0.;prior=-1
    for v in rows:
        a=v['action'];s=v['elapsed'];h=v['host']
        need(s>=prior,'monotone clock');prior=s
        state=resource(h,rr['start'],s,v['rss'],None if held is None else s-held)
        if a=='hold':
            need(state=='hold' and held is None,'unpaired hold')
            held=s
        elif a=='idle':
            need(held is not None and state in ('hold','ready') and all(x.startswith('T') for x in v['states']),'idle')
        elif a=='continue':
            need(held is not None and state=='ready' and v['clear']>=COOL,'not cool')
            total+=s-held;held=None
        else:need(a in ('start','active','end') and held is None and state=='ready','bad event')
    same(rr['held'],total,'idle duration')
    return rr

def received(fresh=False):
    if not fresh:return ordinary.received()
    f=E/'fresh.ndjson'
    if not f.exists():return {}
    records={}
    for line in f.read_text().splitlines():
        c=json.loads(line);n=c['n'];tag=c['tag']
        need(n==ROOT and not records,'fresh target')
        rr=verify_one(tag,n)
        same(c['sha'],sha(log(tag,'json')),'fresh identity')
        same(c['driver'],sha(__file__),'fresh driver')
        same(c['build'],sha(E/'built.json'),'build lock')
        same(c['footprint'],footprint(tag),'peak footprint')
        same(c['replayed'],[n],'exact invocation')
        same(c['elapsed'],rr['elapsed'],'fresh wall')
        records[n]=c
    return records

def main(key):
    lock=batchlock()
    prerequisite()
    confirm_resolution(True)
    o=get(E/'ordinary-pass.json')
    same(o['ledger'],sha(E/'ordinary.ndjson'),'complete ordinary')
    same(o['proof'],sha(E/'built.json'),'same proof')
    same(list(received()),list(ordered_modules()),'ordinary targets')
    need(not received(True),'already accepted')
    n=ROOT;tag='fresh/'+n+'.'+key
    execute(tag,n)
    r=verify_one(tag,n)
    note(E/'fresh.ndjson',dict(n=n,tag=tag,footprint=footprint(tag),driver=sha(__file__),sha=sha(log(tag,'json')),
       build=sha(E/'built.json'),elapsed=r['elapsed'],peak=r['peak'],end=r['end']['utc'],replayed=[n]))
    print('OFFICIAL FRESH PASS',n,r['elapsed'],r['peak'],flush=True)
if __name__=='__main__':main(*sys.argv[1:])
