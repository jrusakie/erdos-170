"""Cross-check the problem, the proof, and the independent replay.

All programs referred to here run outside the project module search path.
Deliberately malformed fixtures are compiled only in isolated directories.
"""
from control import *
from independent_audit import cross_checks, timing
import external as ext
import validate

GATES=['headers','routeheads','axioms','original','slot','types','weights','extra','arithmetic',
       'typesbad','weightsbad','extrabad']
OTHERS=[('equality','Equality'),('equality','RejectedEquality'),('querycontrol','SecantAudit'),
        ('streamcontrol','StreamAudit')]
NEG=['receipts','original','removed','weaker','openHole','extraAxiom','Width.lean',
     'MissingBlock.lean','compile','ordinary','fresh']
def invoke(driver,*params):
    print(utc(),'RUN',driver,*params,flush=True)
    sp.run([PY,'-Bsu',B/(driver+'.py'),*params],cwd=B,env=env(),check=True)
def gates():
    invoke('resolution','scope')
    invoke('validate','current',*GATES)
    for driver,key in OTHERS:invoke(driver,'current',key)
    invoke('adversarial','current',*NEG)
    checked('gates/current-pairs',[BIN/'lean','-j1','-DElab.async=false','--run',B/'companion/ReadPairs.lean'])
    proof=gates_review()
    put(E/'quality.json',proof)
def gates_review():
    prerequisite()
    tags={}
    for step in GATES+[k for _,k in OTHERS]:
        tag='gates/current-'+step
        r=get(log(tag+'.pass','json'))
        expected=1 if step.endswith('bad') or step=='RejectedEquality' else 0
        rr=verify_receipt(tag,expected)
        same(r['receipt'],sha(log(tag,'json')),tag)
        same(r['proof'],sha(E/'plan.json'),'plan')
        same(r['ledger'],sha(E/'compiled.ndjson'),'ledger')
        same(r['common'],sha(B/'control.py'),'control')
        same(r['supervisor'],sha(B/'guard.py'),'monitor')
        same(r['verification'],sha(B/(dict((k,d) for d,k in OTHERS).get(step,'validate')+'.py')),'checker')
        tags[tag]=r['receipt']
    s=readlog('gates/current-axioms')
    rows=printed_axioms(s)
    same([n for n,_ in rows],ROOTS,'axiom targets')
    same(set().union(*(set(a) for _,a in rows)),STANDARD,'axiom union')
    a=log('gates/current-axioms.roots','json')
    same(get(a),dict(rows),'axiom file')
    tag='gates/current-pairs'
    verify_receipt(tag)
    same(log(tag).read_bytes(),(B/'companion/ReadPairs.expected').read_bytes(),'evaluated pair sequence')
    tags[tag]=sha(log(tag,'json'))
    seen=[]
    for item in NEG:
        r=get(E/('neg-current-'+item+'.json'))
        same(r['code'],sha(B/'adversarial.py'),'negative program')
        same(r['common'],sha(B/'control.py'),'common')
        same(r['fixture'],sha(B/'negative/fixtures.json'),'fixtures')
        same(r['build'],sha(E/'built.json'),'negative build')
        same(r['test'],item,'negative type')
        if item=='receipts':continue
        if item in ('compile','ordinary','fresh'):
            cases=[(k+'-'+item,int(k=='Planted' and item!='compile')) for k in ('Sound','Planted')]
        else:
            cases=[(item,int(item in ('removed','weaker','Width.lean','MissingBlock.lean')))]
        for label,exitcode in cases:
            tag='negative/current-'+label
            verify_receipt(tag,exitcode)
            tags[tag]=sha(log(tag,'json'))
            seen.append(label)
    return dict(build=sha(E/'built.json'),controls=NEG,receipts=tags,
                functional_cases=seen,axioms=sha(a),roots=ROOTS,
                evaluated_pairs=sha(B/'companion/ReadPairs.expected'),
                spec=sha(E/'gates/current-original.comparison.json'),
                closure=sha(E/'gates/current-headers.span.json'),resolution=sha(E/'resolution-pass.json'))
def static():
    tag='external/static-check'
    checked(tag,[PY,'-Bu',B/'packet.py','controls'],seconds=180,rss=2*G)
    need('STATIC CONTROLS PASS 170 ' in readlog(tag),'static checks incomplete')
    return timing(tag)
def independent(jobs):
    same(get(E/'quality.json'),gates_review(),'prior tests')
    start=utc()
    st=static()
    invoke('external','graph','primary')
    invoke('external','missing','absent')
    invoke('external','substitution','replaced')
    invoke('merged','launch','duplicate','MergedAudit')
    invoke('merged','inspect','duplicate','primary','duplicate')
    invoke('external','export','proof')
    invoke('external','pair','check','primary','proof','current')
    invoke('external','index','table','proof')
    invoke('witness','fixture')
    invoke('witness','proof','body')
    for mode in ('intact','type','value','page'):
        invoke('external','nano','probe-'+mode,'proof',mode,'1')
    invoke('external','alter','mutated','table')
    invoke('external','cross','correct','table')
    invoke('external','nano','complete','proof','full',str(jobs))
    data=audit_independent()
    same(st,data['static'],'static')
    put(E/'independent.json',dict(start=start,finish=utc(),audit=data))
def audit_independent():
    data=cross_checks(sha(E/'built.json'),sha(E/'gates/current-axioms.roots.json'),'body')
    data['static']=timing('external/static-check')
    need('STATIC CONTROLS PASS 170 ' in readlog('external/static-check'),'static result')
    same(data['declarations'],117738,'primary dependencies')
    same(get(ext.BASE/'inventory-primary.json')['controls'],226,'kernel type and value probes')
    return data
def main(mode,jobs='1'):
    prerequisite()
    same(SCOPE['mode'],'clean','clean verification')
    if mode=='gates':gates()
    elif mode=='independent':independent(int(jobs))
    elif mode=='close':
        same(get(E/'quality.json'),gates_review(),'quality chain')
        same(get(E/'independent.json')['audit'],audit_independent(),'independent audit')
        put(E/'quality-closed.json',dict(utc=utc(),quality=sha(E/'quality.json'),independent=sha(E/'independent.json')))
    else:raise ValueError(mode)
    print('PASS',mode,flush=True)
if __name__=='__main__':main(*sys.argv[1:])
