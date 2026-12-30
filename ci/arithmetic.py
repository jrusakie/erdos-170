#!/usr/bin/env python3
"""Independent arithmetic job. No network operations and no use of Lean objects.

Run from the root with a pinned CPython 3.12 environment. The short
route and the much longer strict archival comparison are different tests.
"""
from pathlib import Path
import argparse
import json
import os
import platform
import resource
import shutil
import subprocess
import sys
import time
from facts import need, digest, snapshot, save, stamp, KIT

SAMPLE=['L1.arb.a5_1','L1.arb.tree','coreT4.filters','referee2.book']


def read(p):
    return json.loads(p.read_bytes())


def plan(root):
    steps=read(root/'certificates/steps.json')['steps']
    ids=[s['id'] for s in steps]
    need(len(ids)==len(set(ids))==165 and all(x in ids for x in SAMPLE),'sample plan')
    need(all(s['quick'] for s in steps if s['id'] in SAMPLE),'probe not available')
    return steps


def sample_report(p):
    r=read(p)
    need(r['restricted'] and r['mode']=='quick' and not r['clean'] and not r['resume'] and
         r['result']=='passed' and r['versions']['pinned_versions'],'sample metadata')
    need(sorted(s['id'] for s in r['steps'])==sorted(SAMPLE) and all(s['result']=='passed' for s in r['steps']),
         'incorrect sample')
    need(set(r['groups'])=={'localization','assembly'} and len(r['checks'])==41 and
         all(s['ok'] for s in r['checks']),'sample checks')


def long_report(p):
    r=read(p)
    need(r['mode']=='full' and r['clean'] and not r['resume'] and not r['restricted'] and
         r['complete'] and r['result']=='passed' and len(r['steps'])==163 and
         len(r['groups'])==14 and len(r['checks'])==527 and
         all(v['ok'] for v in r['checks']),'full validation')


def findings(full):
    desc=['The four-step probe uses stored data elsewhere. The separate short route checked '
          'all 18 stages in a new directory. Its declared inputs and raw logs are included.',
          'The standalone solver and its controls passed, including both independent decimal comparisons.']
    if full:
        desc.append('The strict run covered 163 validation steps, 527 checks in 14 groups, the two generators '
                    'and the negative controls. Only identified durations may differ in the replay.')
    else:
        desc.append('This run did not regenerate the 163-step archive or execute its separate mutation suite.')
    return desc


def describe(report):
    url,workflow_sha=report["run_url"],report["workflow_commit"]
    scope,before,rows=report["scope"],report["sources"],report["commands"]
    desc=findings(scope=="full")
    lines=['# Arithmetic checks, '+scope,'',url or 'Local run','',
           'Revision `'+(before['commit'] or 'local')+'`  ','Tree `'+before['tree']+'`  ',
           'Workflow `'+(workflow_sha or 'local')+'`  ',report['utc_end'],'',*desc,'',
           f"Peak child RSS for the job was {report['peak_child_rss_kb']/1024:.1f} MiB. This is the maximum reported for one child.",'',
           'The analytic arguments that use the inequalities require separate review.','',
           '| Command | Seconds | Exit | Log SHA-256 |','|---|---:|---:|---|']
    for z in rows:
        lines.append(f"| [{z['name']}]({z['name']}.log) | {z['elapsed']:.2f} | {z['exit_status']} | `{z['sha256']}` |")
    return '\n'.join(lines)+'\n'


def run(a):
    root,work=Path.cwd().resolve(),a.destination.resolve()
    need(root!=work and root not in work.parents and work not in root.parents,'use a new independent path')
    need(not work.exists(),'destination exists')
    need(platform.python_implementation()=='CPython' and sys.version_info[:2]==(3,12) and __debug__,'environment')
    for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS','OMP_NUM_THREADS',
                'VECLIB_MAXIMUM_THREADS','NUMEXPR_NUM_THREADS','NUMBA_NUM_THREADS'):
        os.environ[key]='1'
    before=snapshot(root)
    need(before['project']=='lean','this job is for the equation edition')
    plan(root)
    out=work/'reports'
    out.mkdir(parents=True)
    env=os.environ.copy()
    env['PYTHONDONTWRITEBYTECODE']='1'
    dispatched=os.getenv('GITHUB_ACTIONS')=='true'
    url=workflow_sha=None
    if dispatched:
        need(before['commit']==os.environ['TARGET_SHA'],'checked-out revision')
        workflow_sha=os.environ['WORKFLOW_SHA']
        url=(os.environ['GITHUB_SERVER_URL']+'/'+os.environ['GITHUB_REPOSITORY']+
             '/actions/runs/'+os.environ['GITHUB_RUN_ID']+'/attempts/'+os.environ['GITHUB_RUN_ATTEMPT'])
    rows=[]
    report=dict(sources=before,scope=a.scope,utc_start=stamp(),workflow_commit=workflow_sha,run_url=url,
                system=platform.system(),machine=platform.machine(),python=platform.python_version(),
                cache_restores=0,commands=rows)
    save(out/'environment.txt','\n'.join([platform.platform(),sys.version,os.environ.get('CC','cc'),
         'No GitHub build cache. Independent arithmetic job.',before['tree']])+'\n')
    def execute(key,script,*args,marker=None,cwd=root):
        log=out/(key+'.log')
        cmd=[sys.executable,'-IBu',str(script),*map(str,args)]
        print('BEGIN',key,' '.join(cmd[2:]),flush=True)
        ts,clock=stamp(),time.monotonic()
        with log.open('xb') as f:
            p=subprocess.Popen(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
            for line in p.stdout:
                f.write(line)
                f.flush()
                sys.stdout.buffer.write(line)
                sys.stdout.buffer.flush()
            code=p.wait()
        rows.append(dict(name=key,command=cmd[1:],utc_start=ts,utc_end=stamp(),elapsed=time.monotonic()-clock,
                         exit_status=code,sha256=digest(log),bytes=log.stat().st_size))
        need(code==0 and rows[-1]['bytes']>0,'failed or silent phase '+key)
        if marker:need(marker in log.read_text(encoding='utf-8'),'missing marker '+key)
        return log
    execute('quintic','checks/quintic.py',marker='QUINTIC PASS 6 signs, 48 coefficients, 2 controls')
    execute('regroup','checks/regroup.py','--check','lean/checks/ReadPairs.expected',
            marker='REGROUP PASS 318 states, 452 readings, 9 corruptions rejected, 8 boundary checks')
    execute('integrity','verify.py','integrity',marker=': OK')
    execute('probe','verify.py','validate','--quick','--only','localization','assembly','--steps',
            *SAMPLE,'--jobs','1','--work',work/'sample',marker='ALL REQUESTED GROUPS PASSED')
    sample=work/'sample/report-validate-quick.json'
    sample_report(sample)
    shutil.copyfile(sample,out/'sample.json')
    # The single-file solver sees none of the project or certificate inputs.
    single=work/'standalone'
    single.mkdir()
    shutil.copyfile(root/'constant.py',single/'constant.py')
    centre='1.5610178211032992034381358678503554035819193'
    claim=['--claim',centre,'3.2e-43']
    claimed='claim |m_* - '+centre+'| <= 3.2e-43: proved'
    small=execute('mass40','constant.py','--digits','40',*claim,cwd=single,marker=claimed)
    big=execute('mass100','constant.py','--digits','100',*claim,cwd=single,marker=claimed)
    neg=execute('mutations','constant.py','--controls',cwd=single,marker='unchanged candidate: accepted')
    execute('overlap','checks/enclosures.py',small,big,neg,'--paper','paper/sections',marker='ENCLOSURES OK')
    execute('literature','checks/literature.py',big,marker='COMPARISON PASS 15 bounds')
    execute('fast','checks/fast.py','--report',out/'fast',marker='FAST NUMERICAL CHECKS PASS')
    execute('fast-replay','checks/fast.py','--check-report',out/'fast',marker='FAST RECORD OK')
    execute('fast-controls','checks/fast_controls.py',out/'fast',marker='FAST RECORD CONTROLS PASS 7 mutations')
    short=read(out/'fast/report.json')
    need(len(short['stages'])==18 and all(s['exit']==0 for s in short['stages']),'short route')
    report['fast_inputs']=short['inputs_sha256']
    if a.scope=='full':
        w=work/'long'
        execute('long','verify.py','validate','--full','--clean','--jobs',a.jobs,'--memory','4600',
                '--work',w,marker='ALL REQUESTED GROUPS PASSED')
        long_report(w/'report-validate-full.json')
        shutil.copyfile(w/'report-validate-full.json',out/'report-validate-full.json')
        execute('controls','verify.py','controls','--jobs',a.jobs,'--memory','4600','--work',work/'controls',
                marker='ALL ALTERED COPIES REJECTED')
        shutil.copyfile(work/'controls/report-controls.json',out/'report-controls.json')
        execute('regenerate','verify.py','regenerate','--jobs',a.jobs,'--memory','4600','--work',w,'--resume',
                marker='ALL REQUESTED OUTPUTS REPRODUCED')
        shutil.copyfile(w/'report-regenerate.json',out/'report-regenerate.json')
        execute('recheck','checks/audit_certificates.py',out,'--tree',w/'tree','--self-test',
                marker='CERTIFICATE REPORTS OK')
        r=read(out/'report-regenerate.json')
        for z in r['outputs']:
            if z['verdict']=='identical':continue
            n=Path(z['file'])
            need(n.parts[0] in ('code','data') and '..' not in n.parts and not n.is_absolute(),'overlay path')
            target=out/'recomputed'/n
            target.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(w/'tree'/n,target)
        execute('overlay','checks/audit_certificates.py',out,marker='CERTIFICATE REPORTS OK')
    need(snapshot(root)==before,'source tree changed')
    peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if sys.platform=="darwin":
        peak=(peak+1023)//1024
    report.update(complete=True,utc_end=stamp(),findings=findings(a.scope=="full"),peak_child_rss_kb=peak)
    save(out/'report.json',report)
    save(out/'REPORT.md',describe(report))
    entries=[p for p in sorted(out.rglob('*')) if p.is_file()]
    save(out/'SHA256SUMS',''.join(digest(p)+'  '+p.relative_to(out).as_posix()+'\n' for p in entries))
    subprocess.run([sys.executable,'-IB',KIT/'ci/recheck_arithmetic.py',out,'--controls'],check=True)
    print('ARITHMETIC PASS',a.scope,len(rows),'commands',flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scope',choices=('short','full'))
    parser.add_argument('destination',type=Path)
    parser.add_argument('--jobs',type=int,choices=(1,2),default=1)
    try:run(parser.parse_args())
    except (OSError,ValueError,KeyError,subprocess.CalledProcessError) as e:
        sys.exit('ARITHMETIC FAIL '+str(e))
