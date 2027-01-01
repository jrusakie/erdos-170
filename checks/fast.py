#!/usr/bin/env python3
"""Short numerical route in a new directory without the archive of computed bounds.

Requires CPython 3.12, python-flint, NumPy and a C11 compiler with __int128.
Use from a clean checkout after checking SHA256SUMS. This is a calculation
of the estimates for the shorter proofs in the paper. It does not check
those deductions, the original grid computations, or the Lean development.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
from importlib.metadata import version
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
# A stage is successful only after normal exit and all its markers.
STAGES = (
    ('circle', ('--controls',), ('CIRCLE STEP PASS', 'CIRCLE SIX PASS', 'CIRCLE CONTROLS PASS')),
    ('reference', ('--controls',), ('Tangent OK', 'Narrow tests OK', 'Fixed strip OK', 'Cell oscillations OK',
        'Finite matrix witness OK', 'Trial OK', 'C1-C6 OK', 'REFERENCE OK controls=8')),
    ('precision', ('--controls',), ('window and endpoint OK','primal residual <=',
        'adjoint residual <=','100-place prefixes','50-place prefixes','SIGNED PREFIX PASS 138 and 331 places',
        'REJECTED two wrong integers, tie and unguarded comparison 331','PRECISION OK controls=5')),
    ('propagation', (), ('PROPAGATION OK',)),
    ('reference_values', (), ('REFERENCE VALUES OK',)),
    ('response', (), ('RESPONSE OK',)),
    ('smoothing', (), ('H1 OK', 'H2 positive interval OK', 'SMOOTHING OK')),
    ('bernstein', ('--controls',), ('Stage 6 OK 125 boxes', 'Root OK',
        'Shared partition OK', 'REJECTED box 5 D1','All four tables and D1-D10 OK',
        'REJECTED Lean leaf 5 field sq','REJECTED Lean step factors','LEAN LEAVES OK',
        'total 57562 integer kernel calls', 'REJECTED orientation frequency',
        'REJECTED exact cone budget','REJECTED four one-unit Bernstein changes',
        'BERNSTEIN REPLAY OK 114900 claims','SCHEDULE OK 110 tones 25 ends 2740 cones 1201 arches',
        'BERNSTEIN LOCALIZATION OK')),
    ('band', (), ('KERNEL POSITIVITY PASS', 'UNIFORM MOMENTS PASS','BAND CONTROLS PASS')),
    ('legendre', ('--paper','--controls'), ('REJECT strip cap not certified',
                                           'LEGENDRE PAPER PASS')),
    ('mixtures', ('--paper',), ('MIXTURES PAPER PASS', 'MIXTURES PAPER CONTROLS PASS')),
    ('coercivity', (), ('MATRIX CONTROLS PASS', 'COERCIVITY PASS integer Gram matrices 5/5')),
    ('cluster_inputs', ('--controls',), ('REJECT Phi4 quotient','INPUTS OK')),
    ('cluster', ('--controls',), ('CLUSTER OK 37 endpoints',)),
    ('cluster_split', ('--controls',), ('AFFINE CLUSTER OK, 7 Lean rows',
                                         'AFFINE CLUSTER CONTROLS PASS')),
    ('gap_inputs', ('--controls',), ('H INPUT CONTROLS PASS','GAP INPUTS PASS')),
    ('translate', ('--controls',), ('TRANSLATED COSTS CONTROLS PASS',
        'DIRECT CROSS-CHECK PASS','TRANSLATED KERNELS PASS','TRANSLATED BUDGET PASS','TRANSLATIONS PASS')),
    ('assembly', (), ('ASSEMBLY COVER PASS','ASSEMBLY RESERVE PASS','ASSEMBLY STABILITY PASS','ASSEMBLY PASS, 4 controls')),
)
PIN = {'numpy':'2.5.5','python-flint':'0.9.0'}
SECTIONS = ('A-reference','B-auxiliary','04-localization','C-localization','06-kernels',
            'E-kernels','08-cluster','G-cluster','10-assembly','P-cluster')
REF = {'refaudit/approx.json':('a','b','n','breaks','h','w','p'),
       'ref2/Ytilde.json':('n','P','coef')}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds').replace('+00:00','Z')


def digest(data):
    return sha256(data).hexdigest()


def encode(info):
    return (json.dumps(info,indent=2,sort_keys=True,allow_nan=False)+'\n').encode('ascii')


def names():
    for name in [t[0] for t in STAGES]+['bernstein_dual','localization','expansion','translation_budget',
                                           'translation_kernels','fast']:
        yield 'checks/'+name+'.py'
    yield 'checks/bernstein_min.c'
    yield 'checks/bernstein_verify.c'
    yield 'checks/extension.json'
    yield 'checks/candidates/hundred.json'
    yield 'certificates/code/lib/dataio.py'
    yield 'lean/Ruler170/Assembly.lean'
    yield 'lean/Ruler170/Witness.lean'
    yield 'lean/Ruler170/Intervals.lean'
    yield 'lean/Ruler170/LocalRows.lean'
    yield 'lean/Ruler170/ClusterRows.lean'
    for name in ('Centre','Hundred','Expansion'):
        yield 'lean/Ruler170/'+name+'.lean'
    for name in SECTIONS:
        yield 'paper/sections/'+name+'.tex'
    for path in REF:
        yield 'checks/candidates/fixed/'+path
    base = 'certificates/data/l1fin/'
    for name in ['stage1_K12','p_test1','p_test4','q1','q2','q3','run1','chain_root']+[
                 'chain_16_'+str(i) for i in range(16)]:
        yield base+'bak_K40/'+name+'.npz'
    for j in range(6):
        for k in range(2):
            yield base+f'deep80/a{j}_{k}.npz'
    for j in range(4):
        for k in range(2):
            for i in range(2):
                suffix = f'b{j}_{k}_{i}.npz'
                yield base+'deep80/'+suffix
                if j<3:
                    yield base+'deep80/fin/'+suffix


def stage_files(dest):
    manifest = {}
    for name in sorted(names()):
        src = ROOT/name
        require(src.is_file() and src.resolve()==src and name not in manifest,'input '+name)
        data = src.read_bytes()
        key = name.removeprefix('checks/candidates/fixed/')
        if key in REF:
            # Even the residual history of a candidate is excluded.
            raw = json.loads(data)
            data = encode({k:raw[k] for k in REF[key]})
        elif name=='checks/extension.json':
            require(set(json.loads(data))=={'knots','coefficients'},'extension fields')
        manifest[name] = digest(data)
        if dest is not None:
            out = dest/name
            out.parent.mkdir(parents=True,exist_ok=True)
            with out.open('xb') as f:
                f.write(data)
    require(sum(s.endswith('.npz') for s in manifest)==64,'multipliers')
    return manifest


def markers(text, expected):
    if expected[-1] == 'REFERENCE OK controls=8':
        sequence = ['REJECT left strip tangent', 'REJECT cell oscillations',
                    'REJECT inverse proposal failed integer defect test', 'REJECT first residual',
                    'REJECT residual 3', 'REJECT signed tangent moment', 'REJECT C1 Neumann',
                    'REJECT slope direction']
        require([line for line in text.splitlines() if line.startswith('REJECT ')] == sequence,
                'reference rejection sequence')
    for message in expected:
        require(message in text,'missing marker '+message)
    require(text.endswith('\n') and expected[-1] in text.splitlines()[-1],'end of log')


def save(path,data):
    if path:
        with path.open('xb') as f:
            f.write(data)


def run(tree,logdir,inputs):
    # No package is installed, and no existing working directory is reused.
    env = os.environ.copy()
    for var in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS',
                'NUMEXPR_NUM_THREADS','VECLIB_MAXIMUM_THREADS','BLIS_NUM_THREADS'):
        env[var] = '1'
    env['TMPDIR'] = str(tree)
    report = dict(utc_start=now(),system=platform.system(),machine=platform.machine(),
                  python=platform.python_version(),packages=PIN,stages=[],inputs_sha256=digest(encode(inputs)))
    begin = time.monotonic()
    for number,(stage,opts,expected) in enumerate(STAGES,1):
        command = ['-IBu','checks/'+stage+'.py',*opts]
        print('BEGIN',number,'of',len(STAGES),*command[1:],flush=True)
        started,clock=now(),time.monotonic()
        result = subprocess.run([sys.executable,*command],cwd=tree,env=env,
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        elapsed = time.monotonic()-clock
        data = result.stdout
        save(logdir and logdir/(stage+'.log'),data)
        text = data.decode('utf-8')
        if result.returncode:
            print(text,flush=True)
        require(not result.returncode,stage+' exit '+str(result.returncode))
        markers(text,expected)
        report['stages'].append(dict(name=stage,command=command,utc_start=started,
                    utc_end=now(),seconds=round(elapsed,6),bytes=len(data),sha256=digest(data),exit=0))
        print(text.splitlines()[-1],'(%.2f s)'%elapsed,flush=True)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    report.update(utc_end=now(),elapsed=round(time.monotonic()-begin,6),
                  peak_child_rss_kib=rss if platform.system()!='Darwin' else (rss+1023)//1024)
    got = {p.relative_to(tree).as_posix():digest(p.read_bytes()) for p in tree.rglob('*') if p.is_file()}
    require(inputs==got,'the staged tree changed')
    print('FAST NUMERICAL CHECKS PASS',len(STAGES),'stages, %.2f s'%report['elapsed'],flush=True)
    return report


def verify(report, logdir, inputs):
    require((logdir/'report.json').read_bytes()==encode(report),'canonical report')
    require(set(p.name for p in logdir.iterdir())=={'inputs.json','report.json'} |
            {t[0]+'.log' for t in STAGES} and
            all(p.is_file() and not p.is_symlink() for p in logdir.iterdir()),'report directory')
    require(report['inputs_sha256']==digest(encode(inputs)) and
            (logdir/'inputs.json').read_bytes()==encode(inputs),'input hashes')
    require(report['packages']==PIN and report['python'].startswith('3.12.'),'versions')
    require(len(report['stages'])==len(STAGES),'stage count')
    def stamp(s):
        require(s.endswith('Z'),'UTC')
        return datetime.fromisoformat(s)
    first, last = stamp(report['utc_start']), stamp(report['utc_end'])
    require(report['peak_child_rss_kib']>0 and report['elapsed']>0 and
            abs((last-first).total_seconds()-report['elapsed'])<5,'run measurements')
    prev=first
    for row,(name,opts,expected) in zip(report['stages'],STAGES,strict=True):
        a,b = stamp(row['utc_start']),stamp(row['utc_end'])
        require(prev<=a<=b<=last and abs((b-a).total_seconds()-row['seconds'])<5,
                'time '+name)
        prev=b
        require(row['name']==name and row['exit']==0 and row['seconds']>0 and
                row['command']==['-IBu','checks/'+name+'.py',*opts],'command '+name)
        raw=(logdir/(name+'.log')).read_bytes()
        require(row['bytes']==len(raw) and row['sha256']==digest(raw),'log hash '+name)
        markers(raw.decode('utf-8'),expected)
    print('FAST RECORD OK',digest(encode(report)))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    args=parser.add_mutually_exclusive_group()
    args.add_argument('--report',type=Path,help='write new logs to a new directory')
    args.add_argument('--check-report',type=Path,help='check existing records only')
    args.add_argument('--inputs',action='store_true',help='check staging and show digests only')
    opt=parser.parse_args()
    if opt.check_report:
        verify(json.loads((opt.check_report/'report.json').read_bytes()),opt.check_report,stage_files(None))
        return
    logdir = opt.report.resolve() if opt.report else None
    if logdir:
        logdir.mkdir(parents=True,exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='ruler170-') as name:
        tree=Path(name)
        inputs=stage_files(tree)
        print('FAST INPUTS',len(inputs),digest(encode(inputs)),flush=True)
        if opt.inputs:
            for path,h in inputs.items():
                print(h,path)
            return
        # The input-only inventory above requires just the standard library.
        require(platform.python_implementation()=='CPython' and sys.version_info[:2]==(3,12),'CPython 3.12')
        require(__debug__ and sys.flags.optimize==0,'assertions disabled')
        require({k:version(k) for k in PIN}==PIN,'locked versions')
        save(logdir and logdir/'inputs.json',encode(inputs))
        report=run(tree,logdir,inputs)
        if logdir:
            save(logdir/'report.json',encode(report))
            verify(report,logdir,inputs)


if __name__=='__main__':
    main()
