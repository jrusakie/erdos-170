"""Run one full audit, two separate negative processes and an export check.

Assume lean is the pinned binary and LEAN_PATH already points at the new
build, with no imported reference question. Invoked by verify.py.
"""
from pathlib import Path
import sys,os,subprocess,time
import graph
from graph import require
import external,native_audit
def run(lean,out,tools,native=False,export=True,extension=None):
    top='Ruler170'
    require(extension is None or native,'the extension needs the native toolchain')
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    spec=Path(__file__).resolve().parent
    if native:
        spec=out/'driver'
        native_audit.generate(spec)
        if extension is not None:top=extension(spec)
        graph.roots[:]=[tuple(s.split('\t')) for s in (spec/'roots.tsv').read_text(encoding='utf-8').splitlines()]
        graph.mods=(spec/'modules.txt').read_text(encoding="utf-8").splitlines()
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
    if export:
        require(tools is not None,'missing tool configuration')
        external.verify(tools,out,out/'independent',lean.parent/'leanexport' if native else None,top)
    print('AUDIT DRIVER PASS',flush=True)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('lean',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--native',action='store_true')
    p.add_argument('--tools',type=Path)
    p.add_argument('--no-external',action='store_true')
    a=p.parse_args()
    run(a.lean.resolve(strict=True),a.output,a.tools,a.native,not a.no_external)
