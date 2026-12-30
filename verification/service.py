"""One fixed verification transaction. Launched by the host, never by a remote shell."""
import json
import os
from pathlib import Path
import re
import stat
import sys
import threading
import time

BASE = Path('/srv/lean170/run')
sys.path.insert(0,str(BASE))
import chain24 as c

HERE=Path(__file__).resolve().parent
IPC=Path('/run/erdos170')
OUT=IPC/'out'
IN=IPC/'in'
PINS=c.get(HERE/'digests.json')
PENDING=['fresh.ndjson','official/fresh.json','fresh-pass.json','independent-pass.json',
         'external/linux-start.json','linux-gates-end.json','cloud-final.json','consistency-linux.json']
def emit(k, data):
    tmp=OUT/(k+'.new')
    tmp.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    tmp.chmod(0o644)
    os.replace(tmp,OUT/k)

def read_event(p, ident, secs):
    until=time.monotonic()+secs
    while time.monotonic()<until:
        if p.exists():
            fd=os.open(p,os.O_NOFOLLOW|os.O_NONBLOCK|os.O_RDONLY)
            with os.fdopen(fd,'rb') as f:
                st=os.fstat(f.fileno())
                c.need(stat.S_ISREG(st.st_mode) and st.st_size<1024 and json.load(f)==ident, p.name)
            return
        time.sleep(2)
    raise RuntimeError('No matching '+p.name)

def fixed():
    c.need(c.B==BASE and Path.cwd()==BASE and os.geteuid()!=0,'service user')
    c.need(not any((c.E/n).exists() for n in PENDING),'later receipt already present')
    c.need(not list((c.E/'external/steps').glob('*.json')),'independent step already present')
    c.prefix960()
    c.verify_fresh24()
    c.need(c.scripts()==c.get(c.E/'linux-chain-inputs.json'),'driver manifest')
    for k,h in PINS['baseline'].items():
        c.need(c.sha(c.E/k)==h,k)
    c.need(c.sha(c.B/'checks/roots.tsv')==PINS['roots'],'roots')
    plan=c.sources()
    for entry in plan['sources'].values():
        del entry['origin']
    blob=(json.dumps(plan,sort_keys=True,indent=2)+'\n').encode()
    c.need(c.hashlib.sha256(blob).hexdigest()==PINS['public_plan'],'public plan')
    rows=c.linefile(c.E/'compiled.ndjson')
    c.need(len(rows)==len(c.linefile(c.E/'ordinary.ndjson'))==2744,'baseline coverage')
    c.need(all(c.parts(r['name'])==r['outputs'] for r in rows),'object hashes')
    tools=c.get(c.E/'cloud-build-pass.json')['tools']
    for k in ('lean','leanchecker','leanexport','nanoda_bin'):
        c.need(c.sha(c.BIN/k)==tools[k],k)
    nano=c.get(HERE/'nanoda-build.json')
    c.need(c.sha(c.H/'nanoda-build.json')==c.sha(HERE/'nanoda-build.json'),'Nanoda build record')
    c.need(c.sha(c.H/'nanoda/target/release/nanoda_bin')==nano['sha256'] and
           nano['revision']=='7aa17cf6d5aca6a298db935f5a317076db2d1e25' and
           nano['provision']==c.sha(BASE/'provision.sh') and nano['log']==c.sha(c.H/'nanoda-cargo.log'),'independent Nanoda')
    h=c.host(True)
    c.need(not c.safe(h,h) and c.capacity()==16 and h['limit']==29*c.G,'host or resource limits')
    return dict(preflight=True,modules=len(rows),objects=sum(len(x['outputs']) for x in rows),
                sources=plan['sha256'],ordinary=PINS['baseline']['ordinary-pass.json'],
                cpu=c.capacity(),manifest=c.sha(HERE/'digests.json'),service=c.sha(__file__))

def beat(stop, ident):
    while not stop.is_set():
        stage=c.get(c.E/'cloud-status.json')['stage']
        independent=sorted(f.stem for f in (c.E/'external/steps').glob('*.json'))
        emit('progress',dict(identity=ident,phase=stage,utc=c.utc(),steps=independent,
             fresh=(c.E/'fresh-pass.json').is_file(),memory=int((c.CG/'memory.current').read_text()),
             cpu_usec=int((c.CG/'cpu.stat').read_text().split('usage_usec ')[1].split()[0])))
        stop.wait(18)

def publish(ident,start):
    # Closed receipts only. All data have fixed origins and no process environment outside the proof.
    names=['official/fresh.json','official/fresh.log','official/fresh.err','fresh.ndjson','fresh-pass.json',
           'external/linux-start.json','independent-pass.json','linux-gates-end.json','resolution-end.json',
           'linend-verified.json','consistency-linux.json','cloud-final.json']
    steps=c.get(c.E/'independent-pass.json')['steps']
    names += ['external/steps/'+k+'.json' for k in steps if re.fullmatch('[a-z-]+',k)]
    c.need(len(names)==28,'step receipt count')
    docs={n:(c.E/n).read_text() for n in names}
    text=json.dumps(docs)
    c.need(not re.search(r'/Users/|/home/|/root/|BEGIN .*PRIVATE|github_pat_|gh[pousr]_[A-Za-z0-9]{20,}|GITHUB_TOKEN|SSH_AUTH_SOCK',text),'private material')
    emit('result',dict(identity=ident,start=start,documents=docs))

def main():
    if sys.argv[1:]==['probe']:
        print(json.dumps(fixed(),sort_keys=True))
        return
    ident=c.get(IPC/'identity')
    read_event(IN/'request',ident,1800)
    pre=fixed()
    emit('ready',dict(identity=ident,**pre))
    read_event(IN/'armed',ident,300)
    # The operator releases only the specified commit and run, after preserving the superseded attempt.
    read_event(IPC/'released',ident,1800)
    read_event(IN/'start',ident,300)
    owner=(BASE/'cloud-chain.lock').open('a')
    c.fcntl.flock(owner,c.fcntl.LOCK_EX|c.fcntl.LOCK_NB)
    c.need(not any((c.E/n).exists() for n in PENDING),'duplicate run')
    c.need(not list((c.E/'official').glob('fresh.*')),'old attempt still in place')
    start=c.utc()
    emit('started',dict(identity=ident,utc=start))
    stop=threading.Event()
    thread=threading.Thread(target=beat,args=(stop,ident),daemon=True)
    thread.start()
    try:
        # Both ledgers are complete. Revalidate each entry with the original readers, without scheduling any build.
        c.sp.run([c.PY,'-Bu','build170.py'],cwd=BASE,check=True)
        c.sp.run([c.PY,'-Bu','replay24.py','ordinary'],cwd=BASE,check=True)
        for k,h in PINS['baseline'].items():
            c.need(c.sha(c.E/k)==h,k)
        emit('validated',dict(identity=ident,utc=c.utc()))
        c.job('fresh',['replay24.py','fresh'],'fresh-pass.json',1)
        c.job('independent',['independent.py'],'independent-pass.json')
        c.job('official-reread',['replay24.py','reread'],'fresh-pass.json')
        c.gates('close','linux-gates-end.json')
        c.status('integrity')
        c.verify_fresh24()
        c.need(c.get(c.E/'official/fresh.json')['seconds_limit']==86400,'fresh allowance')
        c.finish()
        publish(ident,start)
    finally:
        stop.set()
        thread.join()

if __name__=='__main__':
    try:
        main()
    except Exception as exc:
        if sys.argv[1:]!=['probe']:
            emit('failed',dict(utc=c.utc(),phase=c.current,kind=type(exc).__name__))
        raise
