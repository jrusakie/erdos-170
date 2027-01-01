#!/usr/bin/env python3
"""Verify one stage, or an entire edition, using a fresh external directory.
Existing completed stages are read in full as prerequisites, never inferred
from an exit status. An independently executable audit follows each stage.
"""
from pathlib import Path
import argparse, os, re, subprocess as sp, sys, time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import records as rec, source, audit
from source import HERE, ROOT, need, sha
def path(s):return Path(s).expanduser().resolve()
def options():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stage',choices=(*rec.STAGES,'all'))
    p.add_argument('--work',type=path,required=True)
    p.add_argument('--commit',help='require an exact Git working tree at this full hash')
    p.add_argument('--run',help='workflow run number for binding records')
    p.add_argument('--jobs',type=int,default=os.cpu_count() or 1)
    p.add_argument('--memory',type=int,default=8000,help='arithmetic job scheduling budget, MB')
    p.add_argument('--cache',type=path,help='previously downloaded dependency archives')
    p.add_argument('--toolchain',type=path,help='directory containing bin/lean')
    p.add_argument('--document-python',type=lambda x:str(Path(x).expanduser().absolute()),
                   default=sys.executable,help='Python with paper/requirements.txt')
    p.add_argument('--nanoda-source',type=path,help='Git clone with the pinned revision')
    p.add_argument('--offline',action='store_true',help='require existing tool and dependency downloads')
    a=p.parse_args()
    need(1<=a.jobs<=256 and a.memory>0,'resource settings')
    need(not a.work.is_relative_to(ROOT) and not ROOT.is_relative_to(a.work)
         and all(k not in str(a.work) for k in (':','\n','\r')),'workspace must be separate')
    if a.run is not None:need(a.commit is not None and re.fullmatch('[1-9][0-9]*',a.run),'run identity')
    return a
def verify(a,stage):
    w=a.work
    B=w/'proof'
    K=w/'kernel'
    nano=K/'target/release/nanoda_bin'
    stamp=rec.now()
    base=dict(source=source.verify(a.commit),run=a.run)
    parents=rec.deps(w,stage)
    if parents:
        for prior in rec.ORDER[stage]:
            files=w/'public'/prior
            audit.bound(files,prior,base,rec.deps(w,prior))
    location=w/'trace'/stage
    location.mkdir(parents=True,exist_ok=False)
    detail={}
    def invoke(tag,prog,*params,driver=False,executable=sys.executable):
        log=location/(tag+'.log')
        cmd=[executable,'-Bsu' if driver else '-IBu',str(prog),*map(str,params)]
        started=rec.now()
        print(started,stage,tag,'start',flush=True)
        env={k:os.environ[k] for k in ('PATH','HOME','TMPDIR','CARGO_HOME','RUSTUP_HOME','SDKROOT','SSL_CERT_FILE','LANG') if k in os.environ}
        env.update(LC_ALL='C',PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',
                   OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1')
        with log.open('xb') as f:
            p=sp.run(cmd,env=env,cwd=B if driver else ROOT,stdin=sp.DEVNULL,stdout=f,stderr=sp.STDOUT)
        need(p.returncode==0,(tag,p.returncode,'inspect the private stage log'))
        end=rec.now()
        detail[tag]=dict(start=started,end=end,code=0,transcript=sha(log))
        print(end,stage,tag,'passed',flush=True)
    def proof(driver,action,*args):
        invoke(action,B/(driver+'.py'),action,*args,driver=True)
    def inventory(tag):
        invoke(tag,HERE/'edition.py','inventory','--work',B)
    if stage=='lean':
        need(a.toolchain is not None,'provide --toolchain')
        cache=a.cache or w/'downloads'
        cargo=[]
        if a.nanoda_source:cargo+=['--source',a.nanoda_source]
        if a.offline:
            need(a.nanoda_source and cache.is_dir(),'provide the archives and a Nanoda clone')
            cargo+=['--offline']
        if not a.cache:invoke('fetch',HERE/'edition.py','fetch','--cache',cache)
        invoke('kernel',HERE/'nanoda.py','--work',K,'--jobs',a.jobs,*cargo)
        invoke('setup',HERE/'edition.py','setup','--work',B,'--cache',cache,'--toolchain',a.toolchain,'--nanoda',nano)
        proof('stages','build',a.jobs)
        proof('quality','gates')
        invoke('seeds',HERE/'seeds/check.py','--project',B/'project','--vendor',B/'vendor',
               '--work',w/'seeds','--fixed',ROOT/'checks/candidates/fixed/refaudit/approx.json','--toolchain',a.toolchain)
        proof('stages','ordinary',a.jobs)
        inventory('inventory')
    elif stage=='independent':
        inventory('precheck')
        settings=rec.val(B/'evidence/settings.json')
        invoke('documents',HERE/'documents.py',executable=a.document_python)
        invoke('numerals',HERE/'numerals.py')
        invoke('seven',HERE/'digit_check.py','--project',B/'project','--vendor',B/'vendor',
               '--work',w/'digit-readings','--toolchain',settings['toolchain'])
        invoke('evaluator',HERE/'evaluator.py','--project',B/'project','--vendor',B/'vendor',
               '--work',w/'interpreter','--toolchain',settings['toolchain'])
        invoke('declarations',HERE/'declarations.py','--project',B/'project','--vendor',B/'vendor',
               '--work',w/'claims','--toolchain',settings['toolchain'])
        invoke('article',HERE/'article.py','--project',B/'project','--vendor',B/'vendor',
               '--work',w/'article','--toolchain',settings['toolchain'],'--nanoda',nano,'--jobs',a.jobs)
        invoke('supplement',HERE/'supplement/check.py','--project',B/'project','--vendor',B/'vendor',
               '--work',w/'supplement','--toolchain',settings['toolchain'],'--nanoda',nano)
        invoke('supplement-audit',HERE/'supplement/receipt.py','--work',w/'supplement')
        proof('quality','independent',a.jobs)
        inventory('inventory')
    elif stage=='arithmetic':
        invoke('arithmetic',HERE/'arithmetic.py','full','--work',w/'number','--jobs',a.jobs,'--memory',a.memory)
    elif stage=='fresh':
        for s in ('independent','arithmetic'):
            audited=audit.verify_set(w/'packs',s,base)
            need(all(parents[k]==b for k,b in audited.items()),'unbound predecessor')
        inventory('precheck')
        proof('stages','fresh')
        inventory('inventory')
    elif stage=='close':
        proof('stages','reread')
        proof('quality','close')
        invoke('supplement-audit',HERE/'supplement/receipt.py','--work',w/'supplement')
        invoke('arithmetic-audit',HERE/'arithmetic.py','recheck','--work',w/'number')
        inventory('inventory')
    else:raise ValueError(stage)
    need(source.verify(a.commit)==base['source'],'checkout changed during verification')
    need(rec.deps(w,stage)==parents,'predecessors changed')
    packet=rec.generate(w,stage,base,stamp,parents,detail)
    verified=audit.verify_set(packet.parent,stage,base)
    need({k:v for k,v in verified.items() if k!=stage}==parents,'incorrect chain')
    rec.put(w/'bound'/(stage+'.json'),verified[stage])
    print('STAGE PASS',stage,verified[stage]['packet'],flush=True)
def main():
    os.umask(0o077)
    need(sys.version_info>=(3,12),'Python 3.12 or later required')
    a=options()
    for stage in rec.STAGES if a.stage=='all' else [a.stage]:verify(a,stage)
if __name__=='__main__':main()
