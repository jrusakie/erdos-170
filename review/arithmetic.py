#!/usr/bin/env python3
"""Compute both numerical routes in isolated workspaces and read their records.

The short route stages no precomputed upper bounds. The long validation starts
from its own two inputs. The later generator pass must reproduce their bytes.
The equality test for all other generated outputs permits only named timers.
Independent checks also use some of the arithmetic traces, not just totals.
The export reader runs no code from the evidence.
"""
from pathlib import Path
from fractions import Fraction as Q
import argparse, concurrent.futures, copy, hashlib, json, math, os, re, shutil
import subprocess as sp, sys, tempfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
CERT=ROOT/'certificates'
EXTRA=ROOT/'arithmetic170'
sys.path[:0]=[str(HERE),str(ROOT),str(CERT/'driver')]
from source import index, need, sha
from records import put, new, val, clean_bytes, digest, json_bytes
from arithmetic170 import operands, coverage
import verify, check, timing
PY=sys.executable
DIRECT=('table','criterion','ycert','p1cert','q1cert','minima')
REPORTS=('report-validate-full.json','report-regenerate.json','report-controls.json')
def run(*cmd,log=None):
    args=[PY,'-IBu',*map(str,cmd)]
    print('Running',Path(args[2]).name,*(cmd[1:2] if len(cmd)>1 and str(cmd[1]).isalpha() else []),flush=True)
    env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR','SDKROOT','LANG','LC_ALL') if k in os.environ}
    for k in ('OMP','OPENBLAS','MKL','NUMEXPR','VECLIB_MAXIMUM','BLIS'):env[k+'_NUM_THREADS']='1'
    if log is None:
        sp.run(args,env=env,cwd=ROOT,stdin=sp.DEVNULL,check=True)
    else:
        with log.open('xb') as f:
            sp.run(args,env=env,cwd=ROOT,stdin=sp.DEVNULL,stdout=f,stderr=sp.STDOUT,check=True)
def stable(tree):
    lock=val(EXTRA/'expectations.json')
    need({k:len(v) for k,v in lock.items()}==dict(reference=35,linear=53,details=24,identities=4),'benchmark inventory')
    need(not set(lock['reference'])&set(lock['linear']),'duplicate commitment')
    for kind,group in lock.items():
        for name,expected in group.items():
            f={'details':tree/'cert_details','identities':ROOT}.get(kind,tree)/name
            buf=f.read_bytes()
            if kind in ('reference','linear'):
                body,durations=timing.separate(name,buf)
                need(timing.reconstruct(name,body,durations)==buf,'duration ledger')
                buf=body
            need(digest(buf)==expected,('benchmark comparison',kind,name))
    return {k:len(v) for k,v in lock.items()}
def strict_sample(tree):
    def read(name):return list(map(json.loads,(tree/('data/filtB/'+name+'.jsonl')).read_bytes().splitlines()))
    sample=read('cert_sample')
    table=read('cert_all')
    need(check._same_profiles(sample,table),'inconsistent mixture sample')
    for key in ('lam_lo','eta','p2_upper','p21'):
        altered=copy.deepcopy(sample)
        if key=='p21':
            altered[1][key][0]=math.nextafter(altered[1][key][0],math.inf)
        else:
            altered[1][key]=math.nextafter(altered[1][key],math.inf)
        need(not check._same_profiles(altered,table),('one-ulp change accepted',key))
    for variant in (sample[:2],sample[::-1],[sample[0],sample[0],sample[2]]):
        need(not check._same_profiles(variant,table),'bad mixture selection accepted')
    return dict(all=33,sample=[358,430,516],one_ulp_rejections=4,selection_rejections=3)
def exact_checks(tree,ev):
    report=val(ev/REPORTS[0])
    result=operands.audit(check,tree,CERT,verify,val(CERT/'claims.json'),report['checks'])
    need(len(result['observed'])==527 and result['positive_margins']==301 and result['declared_equalities']==15,'operand census')
    return {'benchmark':stable(tree),'profiles':strict_sample(tree),'operands':result,
            'coverage':coverage.evaluate(tree)}
def table_tests(ev):
    matrix=val(ev/'matrix.json')
    m=matrix['second_inverse']
    need(0<Q(m['integer_upper'])<Q('4.3703') and 0<Q(m['dyadic_upper'])<=Q('4.3703')
         and Q(m['integer_upper'])+Q(m['margin'])==Q('4.3703'),'second inverse')
    need(len(matrix['profile']['sturm'])==13 and len(matrix['profile']['jumps'])==12 and
        all(Q(v)>=0 for v in matrix['profile']['jumps']) and len(matrix['proposals'])==5,'profile geometry')
    summary=val(ev/'directed/summary.json')
    table=val(ev/'directed/table.json')['records']
    need(len(table['records'])==130 and len(table['transfer_slack'])==16,'reference table coverage')
    for entry in table['records'].values():
        need(all(Q(v)>=0 for k in ('decimal_slack','displayed_slack') for v in entry[k]),'reference endpoints')
    need(summary['line_count']==len(summary['rows'])==188 and summary['covering_cells']==436
         and sum(summary['abbreviated_pairs_without_coverage'].values())==128,'directed auxiliary endpoints')
    need(len(val(ev/'directed/minima.json')['records']['results'])==8,'minimum count')
    for kind in DIRECT:need(val(ev/'directed'/(kind+'.json'))['name']==kind,'directed worksheet')
    need(val(ev/'witness.json')['coefficient_count']==980 and val(ev/'decimals.json')['derived_places']==73,
         'fixed witness transcription')
def standalone(ev):
    run(HERE/'supplement/witness.py','--project',ROOT/'lean','--fixed',ROOT/'checks/candidates/fixed/refaudit/approx.json',
        '--regenerated',CERT/'data/refaudit/approx.json',log=ev/'witness.json')
    run(HERE/'supplement/decimals.py','--project',ROOT/'lean','--sections',ROOT/'paper/sections',log=ev/'decimals.json')
def recompute(tree,ev,work,jobs):
    from arithmetic170 import directed, independent
    run(EXTRA/'reductions_test.py',log=ev/'reductions.log')
    run(EXTRA/'precision.py',tree,CERT,ev/'matrix.json')
    put(ev/'independent.json',independent.run(tree,ROOT))
    folder=ev/'directed'
    folder.mkdir()
    def task(kind):
        run(EXTRA/'directed.py',CERT,tree,folder/(kind+'.json'),work/kind,kind)
    with concurrent.futures.ThreadPoolExecutor(min(jobs,len(DIRECT))) as pool:list(pool.map(task,DIRECT))
    put(folder/'summary.json',directed.summary(CERT,tree,folder))
    standalone(ev)
    table_tests(ev)
def archive(w,tree,ev):
    for name in REPORTS:
        src=w/('controls' if name==REPORTS[2] else 'validation')/name
        new(ev/name,src.read_bytes())
    changed=0
    conf={k for s in verify.steps_table() if s['kind']!='generator' for k in s['outputs']}
    need(len(conf)==367,'recomputed output set')
    for v in val(ev/REPORTS[1])['outputs']:
        if v['verdict']!='identical':
            k=v['file']
            need(v['verdict']=='equal up to timing' and k in conf,'unexpected comparison')
            new(ev/'recomputed'/k,(tree/k).read_bytes())
            changed+=1
    print('Archived timer changes in',changed,'outputs',flush=True)
    for f in (tree/'cert_details').iterdir():
        need(f.is_file() and not f.is_symlink() and f.suffix in ('.json','.jsonl'),'detail member')
        new(ev/'details'/f.name,f.read_bytes())
    run(ROOT/'checks/audit_certificates.py',ev,'--tree',tree,'--self-test')
    put(ev/'rational.json',exact_checks(tree,ev))
def comparison_counts(rows):
    # The two inputs regenerated by the solver and the 367 derived files
    # are disjoint populations. Durations may occur only in the latter.
    plan=[(f,s['id'],s['group'],s['kind']) for s in verify.steps_table() for f in s['outputs']]
    wanted={f:(step,group,kind) for f,step,group,kind in plan}
    need(len(plan)==len(wanted)==len(rows)==369 and {r['file'] for r in rows}==set(wanted),
         'file comparison inventory')
    generators=identical=timed=0
    for row in rows:
        k,g,kind=wanted[row['file']]
        verdict=row['verdict']
        need((row['step'],row['group'])==(k,g),'output provenance')
        need(verdict in ('equal up to timing','identical'),'file comparison')
        if kind=='generator':
            need(verdict=='identical','generator output changed')
            generators+=1
        elif verdict=='identical':identical+=1
        else:timed+=1
    need(generators==2 and identical+timed==367,'derived file count')
    return generators,identical,timed
def result(ev):
    generators,same,timed=comparison_counts(val(ev/REPORTS[1])['outputs'])
    files=index(ev)
    for k in files:clean_bytes((ev/k).read_bytes())
    return dict(schema='erdos-170-arithmetic-1',result='passed',mode='full',
                source_sha256=sha(ROOT/'SHA256SUMS'),manifest_sha256=sha(CERT/'MANIFEST.json'),
                groups=14,steps=163,decisive=116,cross_checks=47,generators=2,outputs=367,
                generators_identical=generators,identical=same,timing_only=timed,numeric_differences=0,checks=527,
                controls=17,report_controls=9,fast_stages=18,fast_controls=7,
                evidence_sha256=digest(json_bytes(files)),files=files)
def recheck(ev,record):
    # All actions use the installed checkout. Downloaded evidence is data.
    need(result(ev)==record,'arithmetic envelope')
    run(ROOT/'checks/audit_certificates.py',ev,'--self-test')
    run(ROOT/'checks/fast.py','--check-report',ev/'short')
    run(ROOT/'checks/fast_controls.py',ev/'short')
    table_tests(ev)
    with tempfile.TemporaryDirectory() as td:
        tree=Path(td)/'tree'
        for sub in ('code','data'):shutil.copytree(CERT/sub,tree/sub)
        if (ev/'recomputed').exists():shutil.copytree(ev/'recomputed',tree,dirs_exist_ok=True)
        shutil.copytree(ev/'details',tree/'cert_details')
        need(json_bytes(exact_checks(tree,ev))==(ev/'rational.json').read_bytes(),'rational replay')
        sub=Path(td)/'transcription'
        sub.mkdir()
        standalone(sub)
        for k in ('witness.json','decimals.json'):
            need((ev/k).read_bytes()==(sub/k).read_bytes(),'transcription replay '+k)
        for k in DIRECT:
            data=val(ev/'directed'/(k+'.json'))
            for name,h in data['input'].items():
                need(name in {p for s in verify.steps_table() for p in s['inputs']} and sha(tree/name)==h,'directed input')
            for name,h in data['details'].items():
                need(Path(name).name==name and sha(tree/'cert_details'/name)==h,'directed trace')
    print('ARITHMETIC RECORD PASS 163 527 17 2 367 18',flush=True)
def audit_export(folder):recheck(folder/'evidence',val(folder/'arithmetic.json'))
def full(w,jobs,memory):
    w.mkdir(parents=True,exist_ok=False)
    ev=w/'evidence';ev.mkdir()
    live=w/'validation';tree=live/'tree'
    args=['--work',live,'--jobs',jobs,'--memory',memory]
    run(ROOT/'verify.py','validate','--full','--clean',*args)
    need(val(live/REPORTS[0])['complete'] is True,'incomplete')
    run(ROOT/'verify.py','regenerate','--resume',*args)
    run(ROOT/'verify.py','controls','--work',w/'controls','--jobs',jobs,'--memory',memory)
    run(ROOT/'checks/fast.py','--report',ev/'short')
    archive(w,tree,ev)
    recompute(tree,ev,w/'directed',jobs)
    computed=result(ev)
    recheck(ev,computed)
    put(w/'report.json',computed)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage',choices=('full','recheck'))
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=os.cpu_count() or 1)
    parser.add_argument('--memory',type=int,default=8000)
    a=parser.parse_args()
    w=a.work.resolve()
    need(__debug__ and 1<=a.jobs<=256 and a.memory>0 and not w.is_relative_to(ROOT),'options')
    if a.stage=='full':full(w,a.jobs,a.memory)
    else:recheck(w/'evidence',val(w/'report.json'))
if __name__=='__main__':main()
