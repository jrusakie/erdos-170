"""Evidence chain for the official, isolated #170 run. No project artifact fallback."""
from guard import *
from collections import Counter,defaultdict
import fcntl
C=B/'checks'
U=C/'lean'
V=B/'vendor'
PATHS=[OUT,T/'lib/lean',V]
PY=Path(sys.executable)
SCOPE=get(E/'settings.json')
PLAN=get(E/'plan.json')
ROOT='Ruler170.WeightLimit'
QUESTION='Ruler170.FocusQuestion'
S13='Ruler170.Focus.Lite.Path.Section13.paidS13'
NANO=Path(SCOPE['nanoda'])
NANO_SHA=SCOPE['nanoda_sha256']
STANDARD={'propext','Quot.sound','Classical.choice'}
CLASS=[tuple(s.split('\t')) for s in (C/'roots.tsv').read_text().splitlines()]
ROOTS=[n for k,n in CLASS]
THEOREMS=[n for k,n in CLASS if k!='def']
need(len(ROOTS)==len(set(ROOTS))==170 and len(THEOREMS)==113,'review set')
EXPECTED_ROOTS={ROOT,QUESTION,'Ruler170.FocusDetermination','Ruler170.FastSigns','Ruler170.WeightRule'}
REQUIRED={'Ruler170.Balanced.seven','Ruler170.Arithmetic.formula','Ruler170.Arithmetic.certified','Ruler170.value_eq',
          'Ruler170.Question.erdos170','Erdos170.erdos170.restricted_lower','Erdos170.erdos170.effective_limit',
          'Erdos170.erdos170.lower_by_rigidity','Erdos170.erdos170.minimizers',
          *['Ruler170.Weights.'+s for s in ('determination','limit','elementary','integer_criterion')]}
need(REQUIRED<=set(THEOREMS) and EXPECTED_ROOTS<=PLAN['sources'].keys(),'missing named goal')
def unquote(s):return s.replace('«2d»','2d').replace('«3d»','3d')
def log(tag,suffix='log'):return E/(tag+'.'+suffix)
def readlog(tag):return log(tag).read_text()
def batchlock():
    lock=(B/'building.lock').open('a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    return lock
def same(digest,actual,description='hash'):
    need(digest==actual,(description,digest,actual))
def confirm_inputs():
    c=get(E/'check-sources.json')
    same(c['plan'],sha(E/'plan.json'),'plan')
    for f,h in c['files'].items():same(h,sha(B/f),f)
    for f,h in SCOPE['tools'].items():same(h,sha(BIN/f),f)
    same(NANO_SHA,sha(NANO),'Nanoda')
    same(SCOPE['nanoda_build']['revision'],'7aa17cf6d5aca6a298db935f5a317076db2d1e25','second kernel')
    same(SCOPE['nanoda_build']['binary'],NANO_SHA,'second kernel executable')
    same(PLAN['statement'],sha(C/'work/sharp/route/statement/FormalConjectures/ErdosProblems/170.lean'),'official file')
    same(sha(E/'settings.json'),c['settings'],'configuration')
    same(sha(E/'headers.json'),c['headers'],'headers')
    same(PLAN['sha256'],'129ca2b3c6c78528ed410e9c980d614e2d7554e01b402b7165d5906644c834b4','project digest')
    need(not any(a.is_symlink() for a in P.rglob('*')),'symbolic link in project')
def prerequisite():
    t=get(E/'built.json')
    same(t['mode'],SCOPE['mode'],'mode')
    same(t['settings'],sha(E/'settings.json'),'configuration')
    same(t['ledger'],sha(E/'compiled.ndjson'),'build ledger')
    same(t['plan'],sha(E/'plan.json'),'build lock')
    need(t['compiled']==len(PLAN['order']),'partial compilation')
    confirm_inputs()
def verify_receipt(tag,code=0):
    r=get(log(tag,'json'))
    need(r['exit']==code and r['stop'] is None,(tag,'status',r['exit'],r['stop']))
    need(0<r['peak']<=r['rss_limit'] and 0<r['elapsed']<=r['seconds_limit'],(tag,'budget'))
    need(r['environment']['LEAN_NUM_THREADS']=='1' and r['argv'][:5]==PREFIX,(tag,'options'))
    same(r['supervisor'],sha(B/'guard.py'),'supervisor')
    if sys.platform=='linux':same(r['platform_driver'],sha(B/'linux_guard.py'),'linux supervisor')
    same(r['stdout_sha'],sha(log(tag)),tag+' output')
    same(r['stderr_sha'],sha(log(tag,'err')),tag+' stderr')
    need(not re.search(r'PANIC|Segmentation fault|Abort trap|Bus error',log(tag,'err').read_text(errors='replace')),(tag,'fatal error'))
    return r
def checked(tag,cmd,*,cwd=P,seconds=600,rss=19*G,base=None,stdin=None,custom=None,expect=0,period=.65):
    need(not log(tag,'json').exists(),('use a new tag',tag))
    try:
        run(tag,cmd,PATHS,cwd=cwd,seconds=seconds,rss=rss,base=base,stdin=stdin,custom=custom,period=period)
    except RuntimeError:
        if expect==0 or not log(tag,'json').exists():raise
    r=verify_receipt(tag,expect)
    need(r['cwd']==str(cwd) and r['environment']['LEAN_PATH']==env(PATHS)['LEAN_PATH'] and r['argv'][5:]==list(map(str,cmd)),(tag,'effective command'))
    print(r['end']['utc'],tag,'exit',r['exit'],'seconds',round(r['elapsed'],2),'RSS',r['peak'],flush=True)
    return r
def printed_axioms(s):
    out=[]
    rows=iter(s.splitlines())
    for line in rows:
        # The formatter wraps a long #print axioms record after each comma.
        if re.fullmatch(r"'([^']+)' depends on axioms: \[.*,",line):
            while line.endswith(','):
                cont=next(rows,'')
                need(re.fullmatch(r' +[^\s,\[\]]+[,\]]',cont),('incomplete axioms',line,cont))
                line+=' '+cont.lstrip()
        p=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
        q=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        if p:
            a=p[2].split(', ')
            need(set(a)<=STANDARD and len(a)==len(set(a)),('axioms',line))
            out.append((p[1],a))
        elif q:out.append((q[1],[]))
        elif 'depends on axioms:' in line or 'does not depend on any axioms' in line:
            raise RuntimeError(('bad axiom record',line[:300]))
    return out
def reach(start,edges):
    seen=set();todo=list(start)
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n);todo.extend(edges[n])
    return seen
def clean_text(s,label,warn=True):
    blocked=['uses `sorry`',"uses 'sorry'",'sorryAx','error:','PANIC','[fatal]','Lean.ofReduceBool','Lean.ofReduceNat']
    if warn:blocked.append('warning:')
    need(not any(b in s for b in blocked),('diagnostic',label,[l[:160] for l in s.splitlines() if any(b in l for b in blocked)][:6]))
