"""Cloud-only chain. All state is private to the server. No provider, publication or network calls."""
from inputs170 import *
from dispatch170 import prefix960,linefile,store
import traceback
PY=Path('/usr/bin/python3')
helper=H/'tools/gates/linux_gates.py'
def status(stage,**detail):
    global current
    current=stage
    item=dict(stage=stage,utc=utc(),host=host(True),**detail)
    note(E/'cloud-events.ndjson',item)
    temp=E/('status-'+str(os.getpid())+'.tmp')
    temp.write_text(json.dumps(item,sort_keys=True)+'\n');os.replace(temp,E/'cloud-status.json')
    print(item['utc'],stage,detail,flush=True)
def scripts():
    names=[*B.glob('*.py'),B/'provision.sh',helper,helper.with_name('linux_control.py.in')]
    names=[f for f in names if f.name!='control.py']
    return {str(f.relative_to(H)):sha(f) for f in sorted(names)}
def job(stage,args,expected,threads=None):
    status(stage,workers=threads or capacity())
    command=[PY,'-Bu',*args]
    if threads and stage!='fresh':
        cpus=sorted(os.sched_getaffinity(0))[:threads]
        command=['/usr/bin/taskset','--cpu-list',','.join(str(x) for x in cpus),*command]
    sp.run(command,check=True,cwd=B)
    need((E/expected).is_file(),('receipt required',stage))
    note(E/'cloud-events.ndjson',dict(utc=utc(),passed=stage,receipt=expected,sha=sha(E/expected)))
def gates(mode,result):job('controls-'+mode,[helper,mode,'--root',B],result)
def compile_join():
    status('waiting-for-linux-build')
    with (B/'building.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if (E/'cloud-build-pass.json').exists():return True
    return False
def cool():
    since=time.monotonic();clear=0
    while time.monotonic()-since<300:
        h=host(True)
        if h['available']>12*G and h['psi']<=.02 and not safe(h,h) and h['swap']==0:clear+=1
        else:clear=0
        if clear>=3:return
        time.sleep(5)
    raise RuntimeError('No sustained recovery of available memory')
def preserve(phase,token):
    """Retry only measured resource interruptions. No proof diagnostic can be treated as a successful job."""
    with (B/'building.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        sub='build' if phase=='compile' else 'ordinary'
        rowkey='name' if phase=='compile' else 'n'
        ledger=E/('compiled.ndjson' if phase=='compile' else 'ordinary.ndjson')
        done={x[rowkey] for x in linefile(ledger)}
        plan=get(E/'plan.json')
        files=[]
        for f in (E/sub).glob('*.json'):
            n=f.stem
            if n in done:continue
            r=get(f)
            need(n in plan['sources'] and r['stop'] in ('pressure','time') and r['exit'] in (-15,0,-9)
                 and r['supervisor']==sha(B/'guard.py') and r['end']['swapouts']==r['start']['swapouts'],('not a recoverable resource interruption',n))
            need(sha(f.with_suffix('.log'))==r['stdout_sha'] and sha(f.with_suffix('.err'))==r['stderr_sha'],('incomplete logs',f))
            text=f.with_suffix('.log').read_bytes()+f.with_suffix('.err').read_bytes()
            need(not any(w in text for w in [b'PANIC',b'error:',b'Segmentation fault',b'sorryAx',b'unknown constant',b'Bus error']),('diagnostic',n))
            need(sha(P/rel(n).with_suffix('.lean'))==plan['sources'][n]['source'],'changed source')
            files.extend([f,f.with_suffix('.log'),f.with_suffix('.err')])
            if phase=='compile':files.extend(OUT/rel(n).parent/part for part in parts(n))
        last=linefile(E/'scheduler.ndjson')[-1]
        need(files or (last['stage']==phase and (last['host']['psi']>.05 or last['host']['available']<6*G)),'unknown reason for stop')
        dest=B/'interruptions'/token
        dest.mkdir(exist_ok=False,parents=True)
        for f in files:
            to=dest/f.relative_to(B);to.parent.mkdir(exist_ok=True,parents=True)
            need(f.resolve()==f and f.is_relative_to(B) and not to.exists(),f)
            f.rename(to)
        put(dest/'summary.json',dict(utc=utc(),phase=phase,completed=len(done),ledger=sha(ledger),saved=[str(f.relative_to(B)) for f in files]))
        return len(done)
def retry_resource(phase,command,receipt):
    last=-1
    for limit in ([9,6,4] if phase=='compile' else [12,9,7]):
        token=phase+'-'+str(time.time_ns())
        done=preserve(phase,token)
        need(done>last,'same interruption without progress')
        last=done
        status('cooling-'+phase,completed=done,next_workers=limit)
        cool()
        try:
            job(phase,command,receipt,limit)
            return
        except sp.CalledProcessError:
            if limit<=(4 if phase=="compile" else 7):raise
def finish():
    import control as c
    lock=c.batchlock()
    c.prerequisite()
    prefix960()
    plan=sources()
    z=get(E/'cloud-build-pass.json')
    need(z['distribution']==sha(E/'distribution.json') and inventory()==get(E/'distribution.json'),'complete toolchain identity')
    need(z['inputs']==sha(E/'cloud-inputs.json') and all(sha(B/p)==v for p,v in get(E/'cloud-inputs.json')['inputs'].items()),'inputs changed')
    need(z['vendor']==sha(E/'vendor.json') and get(E/'vendor.json')['files']==get(anchors/'vendor.json')['files'],'vendor changed')
    need(scripts()==get(E/'linux-chain-inputs.json'),'scripts changed')
    need(get(E/'linux-gates-pass.json')['evidence']['root_count']==len(c.ROOTS)==170 and len(c.THEOREMS)==113,'root coverage')
    baseline=get(E/'lin-verified.json');final=get(E/'linend-verified.json')
    need(baseline['combined_objects']==final['combined_objects'] and baseline['outputs']==final['outputs']==13720,'objects')
    ind=get(E/'independent-pass.json')
    need(len(ind['steps'])==16 and all(sha(E/'external/steps'/(k+'.json'))==v for k,v in ind['steps'].items()),'independent check sequence')
    need(ind['checks']['work']==sha(E/'built.json') and ind['checks']['declarations']>0 and ind['checks']['term_pairs']>0,'independent results')
    end=get(E/'linux-gates-end.json')
    for key in ('ordinary','fresh','independent'):need(end['evidence']['later'][key]==sha(E/(key+'-pass.json')),('completion',key))
    need(get(E/'fresh-pass.json')['utc']<=ind['utc']<=get(E/'resolution-end.json')['utc']<=final['utc']<=end['utc'],'phase chronology')
    names=['plan.json','distribution.json','clean.json','vendor.json','ltars.json','cloud-inputs.json','linux-chain-inputs.json',
        'built.json','cloud-build-pass.json','compiled.ndjson','linux-gates-inputs.json','linux-gates-pass.json','resolution-pass.json',
        'ordinary.ndjson','ordinary-pass.json','fresh.ndjson','fresh-pass.json','independent-pass.json','resolution-end.json',
        'linux-gates-end.json','lin-verified.json','linend-verified.json','scheduler.ndjson']
    summary=dict(utc=utc(),target=c.ROOT,statement=plan['statement'],sources=plan['sha256'],modules=len(plan['order']),objects=final['outputs'],
        roots=len(c.ROOTS),theorems=len(c.THEOREMS),ordinary=get(E/'ordinary-pass.json')['checked'],fresh=sha(E/'official/fresh.json'),
        axioms=sorted(c.STANDARD),declarations=ind['checks']['declarations'],term_pairs=ind['checks']['term_pairs'],tools=z['tools'],
        nanoda=sha(c.NANO),artifacts={k:sha(E/k) for k in names},scope='Private Linux verification only. No external review or submission.')
    closing=host(True);need(not safe(closing,closing),'resource pressure at completion')
    put(E/'consistency-linux.json',summary)
    temp=E/'cloud-final.tmp'
    put(temp,dict(end=utc(),verified_on='lean-170',report=sha(E/'consistency-linux.json'),assessment='local Linux controls completed'))
    os.replace(temp,E/'cloud-final.json')
    status('complete',report=sha(E/'consistency-linux.json'))

def verify_fresh24():
    d=B/'snapshots/fresh24'
    need(sha(d/'transition.json')=='533bd9b13e0b09891b6970551eef2ca9300fdbc56933deb35d4475490f62be41','timeout migration')
    v=get(d/'transition.json')
    for f,h in v['archive'].items():need(sha(d/f)==h,('archive',f))
    initial=get(d/'linux-chain-inputs.json')
    need(sha(d/'linux-chain-inputs.json')=='bdb75ab3ed07a88373d3fc5fea15994bd52812d900375381552b4aa2b90eba86','chain04 manifest')
    need(sha(E/'cloud-inputs.json')==sha(d/'cloud-inputs.json'),'identical build inputs')
    current=scripts()
    need(current==dict(initial,**{'run/chain24.py':sha(B/'chain24.py'),'run/replay24.py':sha(d/'replay24.py')}),'only two added drivers')
    need((B/'replay24.py').read_bytes()==(B/'replay170.py').read_bytes().replace(b'limit=43200 if fresh_mode else 900',b'limit=86400 if fresh_mode else 900'),'fresh timeout only')
    prefix=(d/'accepted.ndjson').read_bytes()
    need(prefix.startswith((d/'before.ndjson').read_bytes()) and len(prefix.splitlines())==v['total'],'build history')
    with (E/'compiled.ndjson').open('rb') as f:need(f.read(len(prefix))==prefix,'build prefix')
    for row in map(json.loads,prefix.splitlines()):
        need(sha(E/(row['tag']+'.json'))==row['receipt'],('handoff receipt',row['tag']))

def main():
    owner=(B/'cloud-chain.lock').open('a')
    fcntl.flock(owner,fcntl.LOCK_EX|fcntl.LOCK_NB)
    need(B==Path('/srv/lean170/run') and os.geteuid()!=0 and not (E/'cloud-final.json').exists(),'wrong target or completed run')
    for f in [*B.glob('*.py'),helper]:compile(f.read_bytes(),str(f),'exec')
    prefix960()
    verify_fresh24()
    store(E/'linux-chain-inputs.json',scripts())
    if not compile_join():
        try:job('compile',['build170.py'],'cloud-build-pass.json')
        except sp.CalledProcessError:retry_resource('compile',['build170.py'],'cloud-build-pass.json')
    gates('prepare','linux-gates-inputs.json')
    gates('run','linux-gates-pass.json')
    try:job('ordinary',['replay24.py','ordinary'],'ordinary-pass.json')
    except sp.CalledProcessError:retry_resource('ordinary',['replay24.py','ordinary'],'ordinary-pass.json')
    job('fresh',['replay24.py','fresh'],'fresh-pass.json',1)
    job('independent',['independent.py'],'independent-pass.json')
    job('official-reread',['replay24.py','reread'],'fresh-pass.json')
    gates('close','linux-gates-end.json')
    status('integrity')
    verify_fresh24()
    need(get(E/'official/fresh.json')['seconds_limit']==86400,'fresh allowance')
    finish()
current='startup'
if __name__=='__main__':
    try:main()
    except Exception as exc:
        status('stopped',failed=current,error=str(exc)[:600])
        raise
