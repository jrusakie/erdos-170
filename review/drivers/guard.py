"""Process isolation and measurement. The Lean/Lake commands run unmodified in project/."""
import os,sys,hashlib,json,sysconfig,shutil,time,subprocess as sp,signal,re,resource,platform
from pathlib import Path
from datetime import datetime,timezone
os.umask(0o077)
B=Path(__file__).resolve().parent
P=B/'project'
E=B/'evidence'
T=Path(json.loads((E/'settings.json').read_bytes())['toolchain'])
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
PREFIX=['/usr/bin/time','-l','/usr/bin/nice','-n','0']
def host(full=False):
    v=query(['/usr/bin/vm_stat'])
    k=int(re.search(r'page size of (\d+)',v)[1])
    d={a:int(b) for a,b in re.findall(r'^([^:]+):\s+(\d+)\.',v,re.M)}
    r={'utc':utc(),'pressure':int(query(['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level'])),
       'swapouts':d['Swapouts'],'swapins':d['Swapins'],'available':(d['Pages free']+d['File-backed pages'])*k,
       'disk':shutil.disk_usage(B).free,'limit':os.sysconf('SC_PHYS_PAGES')*os.sysconf('SC_PAGE_SIZE')}
    if full:
        v=query(['/usr/bin/pmset','-g','therm'])
        r.update(swap=query(['/usr/sbin/sysctl','-n','vm.swapusage']),thermal=v,
                 tempok='No thermal warning level' in v and 'No performance warning level' in v)
    return r
def safe(h,orig):
    if h['pressure']>=4:return 'critical pressure'
    if not h.get('tempok',True):return 'thermal'
    if h['disk']<10*G:return 'disk'
def env(paths=()):
    d=dict(HOME=str(B/'home'),TMPDIR=str(B/'tmp'),PATH=f'{BIN}:/usr/bin:/bin:/usr/sbin:/sbin',
           LANG='en_US.UTF-8',LEAN_SYSROOT=str(T),LEAN_ABORT_ON_PANIC='1',PYTHONDONTWRITEBYTECODE='1',
           LEAN_PATH=':'.join(str(p) for p in paths))
    for k in ('LEAN_NUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS','NUMEXPR_NUM_THREADS','NUMBA_NUM_THREADS','BLIS_NUM_THREADS'):d[k]='1'
    return d
def run(tag,cmd,paths=(),cwd=P,seconds=600,rss=19*G,base=None,stdin=None,custom=None,period=.65):
    rec=E/tag
    need(rec.is_relative_to(E) and '..' not in rec.parts and rec.resolve()==rec,tag)
    rec.parent.mkdir(exist_ok=True,parents=True)
    out,err,receipt=[Path(str(rec)+s) for s in ('.log','.err','.json')]
    need(not any(a.exists() for a in (out,err,receipt)),tag)
    init=host(True)
    base=base or init
    need(not safe(init,base),(init,safe(init,base)))
    ar=[*PREFIX,*map(str,cmd)]
    settings=env(paths)
    if custom:settings.update(custom)
    start=time.monotonic()
    report=dict(start=init,argv=ar,cwd=str(cwd),environment=settings,seconds_limit=seconds,rss_limit=rss,
                supervisor=sha(__file__))
    peak=0; samples=0; stop=None;minimum=init['available']; cpu=0.; ticks=0
    with out.open('xb') as f,err.open('xb') as g:
        p=sp.Popen(ar,env=settings,cwd=cwd,stdin=stdin or sp.DEVNULL,stdout=f,stderr=g,start_new_session=True)
        try:
            while p.poll() is None:
                try:p.wait(timeout=period);break
                except sp.TimeoutExpired:pass
                h=host((samples+1)%12==0);samples+=1
                rows=[r.split() for r in query(['/bin/ps','-A','-o','pgid=,rss=,pcpu=']).splitlines()]
                group=[v for v in rows if v[0]==str(p.pid)]
                live=sum(int(v[1])*1024 for v in group)
                peak=max(peak,live);minimum=min(minimum,h['available'])
                cpu=max(cpu,sum(float(v[2]) for v in group))
                stop=safe(h,base) or ('time' if time.monotonic()-start>seconds else 'rss' if live>rss else None)
                if stop:break
                if time.monotonic()-start>ticks+60:
                    ticks=time.monotonic()-start;note(E/'progress.ndjson',dict(tag=tag,elapsed=ticks,rss=live,peak=peak,host=h))
        finally:
            if p.poll() is None:
                try:os.killpg(p.pid,signal.SIGTERM)
                except ProcessLookupError:pass
            try:p.wait(timeout=12)
            except sp.TimeoutExpired:
                try:os.killpg(p.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                p.wait()
    dur=time.monotonic()-start; end=host()
    stat=err.read_text(errors='replace')
    v=re.search(r'(\d+)\s+maximum resident set size',stat)
    spent=re.findall(r'([\d.]+)\s+real\s+([\d.]+)\s+user\s+([\d.]+)\s+sys\b',stat)
    if not v or len(spent)!=1:stop=stop or 'missing time data'
    peak=max(peak,int(v[1]) if v else 0)
    stop=stop or safe(end,base) or ('time' if dur>seconds else 'rss' if peak>rss else None)
    report.update(end=end,elapsed=dur,exit=p.returncode,peak=peak,min_available=minimum,samples=samples,
                  user_seconds=float(spent[0][1]) if spent else None,system_seconds=float(spent[0][2]) if spent else None,
                  sampled_cpu=cpu,cpu_seconds=sum(map(float,spent[0][1:])) if spent else None,stop=stop,stdout_sha=sha(out),stderr_sha=sha(err),pid=p.pid)
    put(receipt,report)
    need(not stop and p.returncode==0 and v,(tag,stop,p.returncode,stat[-550:]))
    return report
def rel(n):return Path(n.replace('.','/'))
def parts(n):
    path=OUT/rel(n)
    return {f.name:sha(f) for ext in ('.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean') if (f:=path.with_suffix(ext)).is_file()}

if sys.platform=='linux':
    from linux_guard import PREFIX,host,run
else:
    need(sys.platform=='darwin','unsupported platform')
