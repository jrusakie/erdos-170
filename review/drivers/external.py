"""Fresh proof graph, export, term crosscheck, adversarial controls and Nanoda.
All stages are serial. The signed-off inputs are local to the same clean build.
"""
from control import *
import threading
BASE=E/'external'
def stamp(d):return {p.name:sha(p) for p in d.iterdir() if p.is_file()}
def tree(tag):return BASE/('graph-'+tag)
def stream(tag):return log('external/export-'+tag)
def indexdir(tag):return BASE/('index-'+tag)
def pathcheck(p):need(p.resolve()==p and p.is_relative_to(BASE),('outside audit',p))
def graphs(token,missing=False,swap=False):
    mode='substitution' if swap else 'missing' if missing else 'graph'
    tag='external/'+mode+'-'+token
    folder=E/tag
    folder.mkdir(parents=True)
    spec=C/'roots.tsv'
    if missing:
        spec=folder/'missing.tsv'
        word='Ruler170.Question.erdos170'
        if swap:word='Ruler170.Balanced.seven'
        with spec.open('x') as out:
            for k,n in CLASS:
                if n==word:
                    if not swap:continue
                    n='Ruler170.Balanced.third';k='theorem'
                out.write(k+'\t'+n+'\n')
    r=checked(tag,[BIN/'lean','-j1','-DElab.async=false','--run',U/'UnionAudit.lean','graph',spec,folder],seconds=900,rss=19*G,expect=int(missing))
    s=readlog(tag)
    if missing:
        need('falta conclusión obligatoria '+word in s+log(tag,'err').read_text() and 'GRAPH PASS' not in s,'wrong missing declaration error')
        return
    clean_text(s,'graph')
    same(re.findall(r'^ROOT (\w+) (.+)$',s,re.M),CLASS,'classified targets')
    for ending in ('exact copy accepted','altered type rejected declTypeMismatch','altered proof rejected declTypeMismatch'):
        same([l.split()[1] for l in s.splitlines() if l.startswith('CONTROL ') and l.endswith(ending)],THEOREMS,ending)
    end=re.fullmatch(r'GRAPH PASS (\d+) (\d+) (\d+)',s.strip().splitlines()[-1])
    need(end and int(end[1])==len(ROOTS) and int(end[2])==len(THEOREMS),'graph ending')
    count=sum(1 for _ in open(folder/'nodes.tsv'))
    need(int(end[3])==count and count>=len(ROOTS),'census')
    need((folder/'local.txt').read_text().splitlines()==ROOTS,'incomplete root list')
    put(BASE/('inventory-'+token+'.json'),dict(when=utc(),roots=ROOTS,count=count,controls=len(THEOREMS)*2,
       files=stamp(folder),receipt=sha(log(tag,'json')),build=sha(E/'built.json'),plan=sha(E/'plan.json')))
def export(token):
    tag='external/export-'+token
    r=checked(tag,[BIN/'leanexport',ROOT,'--',S13,*ROOTS],seconds=10800,rss=19*G,period=1)
    f=log(tag)
    need(f.stat().st_size>0 and r['exit']==0,'empty export')
    with f.open('rb') as g:
        report=json.loads(g.readline())['meta']
        same(report['lean']['githash'],'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9','kernel revision')
        same(report['format']['version'],'3.1.0','export format')
    print('EXPORT',r['stdout_sha'],f.stat().st_size,flush=True)
def bind(gh,ex):
    packet=stream(ex);folder=tree(gh)
    pathcheck(packet);pathcheck(folder)
    g=get(BASE/('inventory-'+gh+'.json'))
    same(g['build'],sha(E/'built.json'),'different build')
    for n,h in g['files'].items():same(sha(folder/n),h,n)
    same(g['receipt'],sha(log('external/graph-'+gh,'json')),'graph command')
    same(g['roots'],ROOTS,'graph roots')
    r=verify_receipt('external/export-'+ex)
    same(r['argv'][5:],[str(BIN/'leanexport'),ROOT,'--',S13,*ROOTS],'export command')
    return packet,folder
def pair(token,gh,ex,ax):
    f,d=bind(gh,ex)
    axfile=E/'gates'/(ax+'-axioms.roots.json')
    same(get(E/'gates'/(ax+'-axioms.pass.json'))['ledger'],sha(E/'compiled.ndjson'),'new axioms')
    tag='external/pair-'+token
    r=checked(tag,[PY,'-Bu',B/'packet.py','pair',f,d,axfile],seconds=1200,rss=8*G)
    need('PAIR PASS ' in readlog(tag),'incomplete comparison')
    data=get(f.with_suffix('.checked.json'))
    same(data['hash'],sha(f),'export changed')
    same(data['declarations'],get(BASE/('inventory-'+gh+'.json'))['count'],'new graph')
    parts={k:sha(f.with_suffix('.'+k+'.ndjson')) for k in ('intact','type','value','page')}
    need(len(set(parts.values()))==4,'ineffective mutation')
    put(BASE/('aligned-'+ex+'.json'),dict(pair=token,graph=gh,export=ex,controls=parts,receipt=sha(log(tag,'json')),
       results=sha(f.with_suffix('.checked.json')),scope=sha(E/'plan.json'),work=sha(E/'built.json'),axioms=sha(axfile)))
def aligned(ex):
    link=get(BASE/('aligned-'+ex+'.json'));f,d=bind(link['graph'],ex)
    same(link['receipt'],sha(log('external/pair-'+link['pair'],'json')),'pair command')
    need(link['scope']==sha(E/'plan.json') and link['work']==sha(E/'built.json') and
         link['results']==sha(f.with_suffix('.checked.json')),'mismatched evidence chain')
    data=get(f.with_suffix('.checked.json'))
    for k,h in data['tables'].items():same(h,sha(d/k),k)
    same(data['roots'],ROOTS,'aligned roots')
    return f,data,link
def index(token,ex):
    f,data,link=aligned(ex)
    d=indexdir(token)
    checked('external/index-'+token,[PY,'-Bu',B/'packet.py','index',f,d],seconds=900,rss=8*G)
    x=get(d/'index.json')
    need(x['hash']==data['hash'] and x['decls']==data['declarations'] and x['mutation'][2]==sha(d/'mutated.bin'),'pair and index mismatch')
    put(BASE/('index-lock-'+token+'.json'),dict(sha=sha(d/'index.json'),stream=ex,attached=sha(BASE/('aligned-'+ex+'.json'))))
def cross(token,idx,alter=False):
    link=get(BASE/('index-lock-'+idx+'.json'))
    d=indexdir(idx);f,data,_=aligned(link['stream'])
    same(link['sha'],sha(d/'index.json'),'changed index')
    same(link['attached'],sha(BASE/('aligned-'+link['stream']+'.json')),'packet control identity')
    x=get(d/'index.json')
    need(x['hash']==data['hash'] and x['decls']==data['declarations'] and x['scope']==sha(E/'plan.json'),'index')
    for k,h in x['files'].items():
        piece=d/(k+'.bin')
        need(piece.stat().st_size==x['sizes'][k] and sha(piece)==h,k)
    if alter:same(x['mutation'][2],sha(d/'mutated.bin'),'alteration')
    which='alter' if alter else 'intact'
    tag='external/cross-'+which+'-'+token
    checked(tag,[BIN/'lean','-j1','-DElab.async=false','--run',U/'FocusCross.lean',ROOT,d,which],seconds=5400,rss=19*G,expect=int(alter),period=1)
    s=readlog(tag)
    if alter:
        need(re.search(r'natural differs \S+ '+str(x['mutation'][0])+r'\b',s+log(tag,'err').read_text()) and 'CROSS PASS' not in s,'wrong numerical rejection')
    else:
        z=re.fullmatch(r'CROSS PASS (\d+) (\d+) (\d+)',s.strip().splitlines()[-1])
        need(z and int(z[1])==data['declarations'] and int(z[2])==data['expressions'] and int(z[3])>0,'wrong structural coverage')
        print(z[0],flush=True)
def observer_pid(cfg):
    # Inspect only descendants of this process (GNU time, then Nanoda).
    remaining=[os.getpid()]
    seen=set()
    while remaining:
        item=remaining.pop()
        if item in seen:continue
        seen.add(item)
        proc=Path('/proc')/str(item)
        try:
            if os.readlink(proc/'exe')==str(NANO):
                argv=(proc/'cmdline').read_bytes().split(b'\0')
                if argv==[os.fsencode(NANO),os.fsencode(cfg),b'']:return proc
            for thread in (proc/'task').iterdir():
                try:remaining.extend(map(int,(thread/'children').read_text().split()))
                except (OSError,ValueError):continue
        except OSError:continue
    return None

def observe_linux(cfg,packet,tag,num,event):
    # A Linux observation records actual worker names, consumed CPU ticks and
    # the three file descriptors. No claim of parallelism without a sample.
    while not event.wait(1.0):
        proc=observer_pid(cfg)
        if proc is None:continue
        try:
            frames=[]
            for thread in (proc/'task').iterdir():
                stat=(thread/'stat').read_text().rsplit(') ',1)[1].split()
                frames.append(dict(tid=int(thread.name),name=(thread/'comm').read_text().strip(),
                                   state=stat[0],ticks=int(stat[11])+int(stat[12])))
            workers={x['name'] for x in frames if x['tid']!=int(proc.name) and x['ticks']>0}
            if len(frames)!=num+1 or workers!={'thread_'+str(i) for i in range(num)}:continue
            fds=[os.readlink(proc/'fd'/str(i)) for i in range(3)]
            if fds!=list(map(str,[packet,log(tag),log(tag,'err')])):continue
            put(log(tag+'.observed','json'),dict(utc=utc(),pid=int(proc.name),config=sha(cfg),
                frames=frames,fds=fds,ticks_per_second=os.sysconf('SC_CLK_TCK')))
            return
        except (OSError,IndexError,ValueError):continue

def observe(cfg,packet,tag,num,event):
    if sys.platform=='linux':return observe_linux(cfg,packet,tag,num,event)
    # A safety observer samples the one Nanoda child. No unrelated process data is logged.
    while not event.wait(3.0):
        rows=query(['/bin/ps','-A','-o','pid=,ppid=,pgid=,command=']).splitlines()
        ids=[int(v[0]) for s in rows if len(v:=s.split(None,3))==4 and v[3]==str(NANO)+' '+str(cfg)]
        if len(ids)!=1:continue
        pid=ids[0]
        try:
            raw=sp.check_output(['/bin/ps','-M','-p',str(pid),'-o','pid=,state=,pcpu=,time='],text=True,stderr=sp.DEVNULL).splitlines()
            frames=[l.split()[-4:] for l in raw[1:]]
            if len(frames)!=num+1 or not all(a[0]==str(pid) for a in frames):continue
            if sum(float(r[2])>0 for r in frames)<num:continue
            fds=sp.check_output(['/usr/sbin/lsof','-nP','-a','-p',str(pid),'-d','0,1,2','-Fn'],text=True,stderr=sp.DEVNULL).splitlines()
            if [x[1:] for x in fds if x.startswith('n')]!=list(map(str,[packet,log(tag),log(tag,'err')])):continue
            put(log(tag+'.observed','json'),dict(utc=utc(),pid=pid,config=sha(cfg),frames=frames,fds=fds))
            return
        except (sp.CalledProcessError,ProcessLookupError,ValueError):continue
def nano(token,ex,mode,count):
    num=int(count);full=mode=='full';reject=mode in ('value','type','page')
    need(mode in ('intact','type','value','page','full') and 1<=num<=max(1,os.cpu_count() or 1),'Nanoda mode')
    same(sha(NANO),NANO_SHA,'checker before execution')
    f,data,link=aligned(ex)
    p=f if full else f.with_suffix('.'+mode+'.ndjson')
    tag='external/nano-'+mode+'-'+token
    config=log(tag+'.config','json');types=log(tag+'.types','txt')
    need(sha(p)==(data['hash'] if full else link['controls'][mode]),'wrong stream')
    stat=(p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns)
    expected=data['declarations'] if full else data['prefix'][1]
    settings=dict(use_stdin=True,num_threads=num,stack_size_bytes=536870912,permitted_axioms=sorted(STANDARD),
        unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,print_success_message=True,print_axioms=full)
    if full:
        with types.open('x'):pass
        settings.update(pp_declars=ROOTS,pp_to_stdout=False,pp_output_path=str(types),
           pp_options=dict(all=False,explicit=False,universes=False,notation=True,proofs=False,indent=2,width=110,declar_sep='\n\n'))
    put(config,settings)
    event=threading.Event()
    sampler=threading.Thread(target=observe,args=(config,p,tag,num,event)) if full else None
    if sampler:sampler.start()
    try:
        with p.open('rb') as inp:
            r=checked(tag,[NANO,config],seconds=28800 if full else 600,rss=20*G if full else 4*G,
               stdin=inp,custom={'MallocSpaceEfficient':'1','RUST_BACKTRACE':'0'},expect=101 if reject else 0)
    finally:
        event.set()
        if sampler:sampler.join()
    same(stat,(p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns),'input changed')
    same(sha(p),data['hash'] if full else link['controls'][mode],'input hash changed')
    same(settings,get(config),'configuration changed')
    same(sha(NANO),NANO_SHA,'checker changed')
    s=readlog(tag)
    if reject:
        need('assertion failed: self.def_eq(u, v)' in log(tag,'err').read_text() and 'no errors' not in s,'wrong rejection')
    else:
        same(f'Checked {expected} declarations with no errors',s.strip(),'Nanoda terminal output')
        print(s.strip(),flush=True)
    details={}
    if full:
        txt=types.read_text()
        names=re.findall(r'^(?:theorem|def|inductive) ([^\s{]+?)(?:\.\{[^}]*\})? ',txt,re.M)
        same(names,ROOTS,'Nanoda printed roots')
        same(set(re.findall(r'^axiom ([^\s{]+?)(?:\.\{[^}]*\})? ',txt,re.M)),STANDARD,'Nanoda axioms')
        obs=log(tag+'.observed','json')
        details=dict(types=sha(types),roots=names,observation=sha(obs) if obs.exists() else None)
    put(log(tag+'.binding','json'),dict(receipt=sha(log(tag,'json')),packet=str(p),packet_sha=sha(p),cfg=sha(config),
        workers=num,verifier=NANO_SHA,build=sha(E/'built.json'),evidence=sha(BASE/('aligned-'+ex+'.json')),expected=expected,**details))
def main(mode,token,*args):
    lock=batchlock()
    prerequisite()
    BASE.mkdir(exist_ok=True)
    if mode=='graph':graphs(token)
    elif mode=='missing':graphs(token,True)
    elif mode=='substitution':graphs(token,True,True)
    elif mode=='export':export(token)
    elif mode=='pair':pair(token,*args)
    elif mode=='index':index(token,*args)
    elif mode=='cross':cross(token,*args)
    elif mode=='alter':cross(token,*args,alter=True)
    elif mode=='nano':nano(token,*args)
    else:raise ValueError(mode)
    put(BASE/('pass-'+mode+'-'+token+'.json'),dict(utc=utc(),action=mode,params=args,token=token,build=sha(E/'built.json'),
        code=sha(__file__),common=sha(B/'control.py'),supervisor=sha(B/'guard.py'),packet=sha(B/'packet.py')))
    print('PASS',mode,token,flush=True)
if __name__=='__main__':main(*sys.argv[1:])
