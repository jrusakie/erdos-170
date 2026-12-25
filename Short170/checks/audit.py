"""Run one full audit, two separate negative processes and an export check.

Assume lean is the pinned binary and LEAN_PATH already points at the new
build, with no imported reference question. Invoked by verify.py.
"""
from pathlib import Path
import sys,os,subprocess,time
import graph
from graph import require
import external
def run(lean,out,bin,phase='all'):
    out=out.resolve()
    spec=Path(__file__).resolve().parent
    if phase=='external':
        require(out.is_dir(),'missing positive replay')
        graph.validate((out/'replay.log').read_text(encoding="utf-8"),0)
        external.verify(bin,out,out/'independent',lean.parent/'leanexport')
        print('AUDIT DRIVER PASS',flush=True)
        return
    out.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_ABORT_ON_PANIC='1')
    for mode,rejection in [('missing','missing declaration Erdos170.erdos170.intentionallyMissing'),
                           ('taint','disallowed postulate Audit170.untrusted'),('replay',None)]:
        place=out if not rejection else out/mode
        if place!=out:place.mkdir()
        log=place/(mode+'.log')
        cmd=[lean,'-j1','--run',spec/'Replay.lean',spec,place,mode]
        print('BEGIN',mode,flush=True)
        start=time.monotonic()
        with log.open('xb') as f:
            p=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600)
        text=log.read_text(encoding="utf-8")
        print('END',mode,'exit',p.returncode,'seconds',round(time.monotonic()-start,1),
              text.splitlines()[-1:] or '[empty]',flush=True)
        if rejection:
            require(p.returncode==1 and text.strip()=='uncaught exception: '+rejection,
                    'wrong negative test result '+mode)
        else:
            require(p.returncode==0,'kernel replay failed')
            graph.analyze(out,p.returncode)
    if phase=='all':external.verify(bin,out,out/'independent',lean.parent/'leanexport')
    print('AUDIT DRIVER PASS' if phase=='all' else 'KERNEL PASS',flush=True)
