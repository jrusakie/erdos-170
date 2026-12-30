"""One-way requests and read-only reports for one Actions run. Never run a caller-supplied command."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import sys
import time
import zlib

IPC=Path('/run/erdos170')
HERE=Path(__file__).resolve().parent
IN=IPC/'in'
OUT=IPC/'out'

def check(ok,why):
    if not ok: raise RuntimeError(why)
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def get(f):
    return json.loads(f.read_bytes())
def ident():
    keys=['GITHUB_SHA','GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT']
    v=[os.environ[k] for k in keys]
    check(re.fullmatch('[a-f0-9]{40}',v[0]) and all(x.isdigit() for x in v[1:]),'identity')
    check(os.environ['GITHUB_REPOSITORY']=='jrusakie/erdos-170' and os.environ['GITHUB_ACTOR']=='jrusakie','wrong project')
    return dict(commit=v[0],run=v[1],attempt=v[2])
def send(what):
    target=IN/what
    tmp=IN/(what+'.pending')
    with tmp.open('x') as out:
        json.dump(ident(),out)
    tmp.chmod(0o644)
    os.link(tmp,target)
    tmp.unlink()
def check_state():
    if (OUT/'failed').exists():
        state=get(OUT/'failed')
        raise RuntimeError('Verification failed at '+str(state['phase'])+': '+state['kind'])
def wait(path,seconds):
    deadline=time.monotonic()+seconds
    while time.monotonic()<deadline:
        check_state()
        if path.is_file():return get(path)
        time.sleep(3)
    raise RuntimeError('Timeout waiting for '+path.name)
def arm():
    check(ident()==get(IPC/'identity'),'host run mismatch')
    send('request')
    r=wait(OUT/'ready',600)
    check(r['identity']==ident() and r['preflight'] and r['cpu']==16 and r['modules']==2744 and r['objects']==13720,'scope')
    check(r['service']==sha(HERE/'service.py') and r['manifest']==sha(HERE/'digests.json'),'preflight code')
    check(r['sources']=='362d5db431b3dc9e0f202223112b1cc00e2e54e0892db50ce22734680f46411b' and
          r['ordinary']==get(HERE/'digests.json')['baseline']['ordinary-pass.json'],'input provenance')
    print('Host preflight passed',json.dumps(r,sort_keys=True),flush=True)
    send('armed')
def launch():
    check(wait(IPC/'released',1800)==ident(),'release mismatch')
    send('start')
    for s in ['started','validated']:
        m=wait(OUT/s,1200)
        check(m['identity']==ident(),'different run')
        print(s,m['utc'],flush=True)
    print('Invoked official LeanChecker -v --fresh Ruler170.WeightLimit with a 24 h bound.',flush=True)
def observe(duration):
    deadline=time.monotonic()+duration
    last=None
    next_log=0
    while time.monotonic()<deadline:
        check_state()
        if (OUT/'result').is_file():return
        if (OUT/'progress').exists():
            v=get(OUT/'progress')
            check(v['identity']==ident(),'progress mismatch')
            age=(datetime.datetime.now(datetime.timezone.utc)-datetime.datetime.fromisoformat(v['utc'])).total_seconds()
            check(-60<age<600,'heartbeat missing')
            key=(v['phase'],v['fresh'],len(v['steps']))
            if key!=last or time.monotonic()>=next_log:
                print(v['utc'],'stage',key[0],'fresh accepted',key[1],'independent',key[2],'/ 16',
                      'cgroup CPU seconds',v['cpu_usec']//1000000,'memory MiB',v['memory']//2**20,flush=True)
                last=key
                next_log=time.monotonic()+240
        time.sleep(15)
def finish():
    check_state()
    f=OUT/'result'
    r=get(f)
    check(r['identity']==ident() and len(r['documents'])==28,'incomplete report')
    report=json.loads(r['documents']['consistency-linux.json'])
    print('Linux receipts ready. Independent hosted validation follows.')
    print('Receipt SHA-256',sha(f),'declarations',report['declarations'],'term pairs',report['term_pairs'])
    data=zlib.compress(f.read_bytes(),9).hex()
    check(len(data)<320000,'oversize report')
    # Job outputs are transported by the runner. No long-lived repository credential.
    with open(os.environ['GITHUB_OUTPUT'],'a') as out:
        for i in range(4):
            print('r'+str(i)+'='+data[i*80000:(i+1)*80000],file=out)
        print('digest='+sha(f),file=out)

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='observe':
        observe(10800)
    else:
        {'arm':arm,'launch':launch,'finish':finish}[mode]()
