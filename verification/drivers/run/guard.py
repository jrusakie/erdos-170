"""Linux host supervisor. The Lean/Lake commands run unmodified in project/."""
import os,sys,hashlib,json,sysconfig,shutil,time,subprocess as sp,signal,re,resource,platform
from pathlib import Path
from datetime import datetime,timezone
os.umask(0o077)
B=Path(__file__).resolve().parent
P=B/'project'
E=B/'evidence'
S=B.parent/'sharp'
A=B.parent/'ship/Erdos170-3.1.0/lean'
T=B.parent/'toolchain'
BIN=T/'bin'
OUT=P/'.lake/build/lib/lean'
G=2**30
def need(test,s):
    if not test: raise RuntimeError(s)
def utc():return datetime.now(timezone.utc).isoformat(timespec='milliseconds')
def sha(f):
    with open(f,'rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def get(f):return json.loads(Path(f).read_bytes())
def put(f,data):
    with Path(f).open('x') as out:json.dump(data,out,sort_keys=True,indent=2);out.write('\n')
def note(f,data):
    with Path(f).open('a') as out:out.write(json.dumps(data,sort_keys=True)+'\n')
def query(c):return sp.check_output(c,text=True).strip()
def env(paths=()):
    d=dict(HOME=str(B/'home'),TMPDIR=str(B/'tmp'),PATH=f'{BIN}:/usr/bin:/bin:/usr/sbin:/sbin',
           LANG='C.UTF-8',LEAN_SYSROOT=str(T),LEAN_ABORT_ON_PANIC='1',PYTHONDONTWRITEBYTECODE='1',
           LEAN_PATH=':'.join(str(p) for p in paths))
    for k in ('LEAN_NUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS','NUMEXPR_NUM_THREADS','NUMBA_NUM_THREADS','BLIS_NUM_THREADS'):d[k]='1'
    return d
def rel(n):return Path(n.replace('.','/'))
def parts(n):
    path=OUT/rel(n)
    return {f.name:sha(f) for ext in ('.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean') if (f:=path.with_suffix(ext)).is_file()}
import fcntl, threading
from linux_workers import capacity
PREFIX=['/usr/bin/time','-f','LINUX_RUSAGE maxrss_kib=%M user=%U sys=%S status=%x','/usr/bin/env','--']
def cgdir():
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if line.startswith('0::'):
            p=Path('/sys/fs/cgroup')/line[3:].lstrip('/')
            if '..' not in p.parts:return p
    raise RuntimeError('cgroup v2 required')
CG=cgdir()
def host(full=False):
    mem={l.split(':')[0]:int(l.split()[1])*1024 for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith(('MemAvailable:','MemTotal:','SwapFree:','SwapTotal:'))}
    v={k:int(n) for k,n in (ln.split() for ln in Path('/proc/vmstat').read_text().splitlines() if ln.startswith('pswp'))}
    x=Path('/proc/pressure/memory').read_text()
    psi=float(re.search(r'full avg10=([0-9.]+)',x)[1])
    cap=(CG/'memory.max').read_text().strip() if (CG/'memory.max').is_file() else 'max'
    ceiling=int(cap) if cap!='max' else mem['MemTotal']
    s={a:int(b) for a,b in (ln.split() for ln in (CG/'memory.stat').read_text().splitlines())}
    reserve=ceiling-s['anon']-s.get('shmem',0)-s.get('kernel',0)
    avail=min(reserve,mem['MemAvailable'])
    r=dict(utc=utc(),pressure=3 if avail<2*G else (2 if (avail<4*G and psi>1) or (avail<8*G and psi>10) else 1),
           available=avail,anon=s['anon'],swapouts=v['pswpout'],swapins=v['pswpin'],psi=psi,
           disk=shutil.disk_usage(B).free,limit=ceiling)
    if full:
        temp={}
        for path in Path('/sys/class/thermal').glob('thermal_zone*/temp'):
            try:temp[path.parent.name]=int(path.read_text().strip())
            except (OSError,ValueError):pass
        r.update(swap=mem['SwapTotal']-mem['SwapFree'],thermal=temp or 'unavailable in VM',tempok=all(t<93000 for t in temp.values()),cpus=capacity())
    return r
def safe(h,orig):
    if h['pressure']!=1:return 'pressure'
    if h['swapouts']>orig['swapouts']:return 'swapouts'
    if not h.get('tempok',True):return 'thermal'
    if h['disk']<12*G:return 'disk'
def family(pid):
    stack=[pid];seen=set();rss=cpu=0
    while stack:
        p=stack.pop()
        if p in seen:continue
        seen.add(p)
        try:
            proc=Path('/proc')/str(p)
            a=(proc/'stat').read_text().rsplit(')',1)[1].split()
            if int(a[2])!=pid:continue
            rss+=int(a[21])*os.sysconf('SC_PAGE_SIZE')
            cpu+=int(a[11])+int(a[12])
            stack.extend(int(child) for child in (proc/'task'/str(p)/'children').read_text().split())
        except (FileNotFoundError,ProcessLookupError):continue
    return rss,cpu/os.sysconf('SC_CLK_TCK')
def run(tag,cmd,paths=(),cwd=P,seconds=90,rss=4*G,base=None,stdin=None,custom=None,period=.65):
    rec=E/tag
    need(rec.is_relative_to(E) and '..' not in rec.parts and rec.resolve()==rec,tag)
    rec.parent.mkdir(exist_ok=True,parents=True)
    out,err,receipt=[Path(str(rec)+s) for s in ('.log','.err','.json')]
    need(not any(a.exists() for a in (out,err,receipt)),tag)
    init=host(True);base=base or init
    need(not safe(init,base),(init,safe(init,base)))
    ar=[*PREFIX,*map(str,cmd)]
    settings=env(paths)
    if custom:settings.update(custom)
    start=time.monotonic()
    report=dict(start=init,argv=ar,cwd=str(cwd),environment=settings,seconds_limit=seconds,rss_limit=rss,supervisor=sha(__file__))
    peak=0;samples=0;stop=None;minimum=init['available'];cpu=0.;last=0.
    with out.open('xb') as f,err.open('xb') as g:
        p=sp.Popen(ar,env=settings,cwd=cwd,stdin=stdin or sp.DEVNULL,stdout=f,stderr=g,start_new_session=True)
        try:
            while p.poll() is None:
                try:p.wait(timeout=period);break
                except sp.TimeoutExpired:pass
                h=host((samples+1)%12==0);samples+=1
                live,spent=family(p.pid)
                peak=max(peak,live);minimum=min(minimum,h['available'])
                ticks=time.monotonic()-start
                cpu=max(cpu,100*spent/max(.01,ticks))
                stop=safe(h,base) or ('time' if ticks>seconds else 'rss' if live>rss else None)
                if stop:break
                if ticks-last>45:
                    last=ticks;note(E/'progress.ndjson',dict(tag=tag,elapsed=ticks,rss=live,peak=peak,cpu_seconds=spent,host=h))
        finally:
            if p.poll() is None:
                try:os.killpg(p.pid,signal.SIGTERM)
                except ProcessLookupError:pass
                try:p.wait(timeout=6)
                except sp.TimeoutExpired:
                    try:os.killpg(p.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
            p.wait()
    dur=time.monotonic()-start;end=host()
    with err.open('rb') as f:
        f.seek(max(0,err.stat().st_size-8192));stat=f.read().decode(errors='replace')
    v=re.search(r'LINUX_RUSAGE maxrss_kib=(\d+) user=([\d.]+) sys=([\d.]+) status=(\d+)\s*\Z',stat)
    if v:peak=max(peak,int(v[1])*1024)
    stop=stop or safe(end,base) or ('time' if dur>seconds else 'rss' if peak>rss else 'measurement' if not v or peak<=0 or int(v[4])!=p.returncode else None)
    report.update(end=end,elapsed=dur,exit=p.returncode,peak=peak,min_available=minimum,samples=samples,
                  sampled_cpu=cpu,cpu_seconds=(float(v[2])+float(v[3]) if v else None),stop=stop,stdout_sha=sha(out),stderr_sha=sha(err),pid=p.pid)
    put(receipt,report)
    need(not stop and p.returncode==0,(tag,stop,p.returncode,stat[-550:]))
    return report

# Only the fixed, verified Linux prefix can use the first supervisor. All other receipts bind to this revision.
from functools import lru_cache
@lru_cache(maxsize=1)
def prefix539():
    src=B/'snapshots/first539'
    need(sha(src/'compiled.ndjson')=='8f659a04519ba3173df401257730cf8edc9313e807164fdee74e6193d4a4ba50','earlier ledger')
    need(sha(src/'cloud-inputs.json')=='f2060716b805a8caa147b0956a2e3a00c5d78947588dd4c8b614b9f6ea8339bd','earlier inputs')
    meta=get(src/'cloud-inputs.json')
    for f,h in meta['inputs'].items():
        old=src/f if (src/f).is_file() else B/f
        need(sha(old)==h,('prior input',old))
    need(meta['env']==env([OUT,T/'lib/lean',B/'vendor']),'prior environment')
    raw=(src/'compiled.ndjson').read_bytes()
    with (E/'compiled.ndjson').open('rb') as current:need(current.read(len(raw))==raw,'compiled prefix consistency')
    rows=[json.loads(line) for line in raw.splitlines()]
    need(len(rows)==539,'earlier count')
    return {r['tag']:r['receipt'] for r in rows},sha(src/'guard.py')
def expected_guard(tag):
    if tag.startswith('build/'):
        refs,digest=prefix539()
        if tag in refs:
            need(refs[tag]==sha(E/(tag+'.json')),('pinned earlier receipt',tag))
            return digest
    return sha(B/'guard.py')
