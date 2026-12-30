"""One isolated validation action at a time after the last build receipt."""
from control import *
REPLACEMENTS={'AuxArithmetic.lean':('AuxArithmeticV2.lean','4a04f473a75150bc6869d970acbda22e48424df6a532d9d41509993470fa81c2'),
    'ExtraTypes.lean':('ExtraTypesV2.lean','d65818ada682ac88f69f78ac6459b0cbf720acdbd773a101105eb216f95bd39d'),
    'Axioms.lean':('AxiomsV2.lean','ad8a72525536b2719aaee1b851eb89a5ee89eead7d4af3f4ec21fc29db1908b2'),
    'OwnHeaders.lean':('OwnHeadersV2.lean','41dac6e03d18d65655e56b8670de7c11c3e86afa2b3c7f73ed748ceafbea2a6c')}
def checked_input(name):
    if name not in REPLACEMENTS:return U/name
    new,digest=REPLACEMENTS[name]
    f=B/'companion'/new
    same(digest,sha(f),'additional checker '+name)
    return f
def headers(tag):
    checked(tag,[BIN/'lean','-j1','-DElab.async=false','--run',checked_input('OwnHeaders.lean'),C/'modules.txt'])
    s=readlog(tag);clean_text(s,tag)
    lines=s.splitlines()
    need(lines[-1]=='HEADER PASS '+str(len(PLAN['order'])),'incomplete headers')
    mapping={};edges=defaultdict(list);deps={};paths=[]
    for line in lines[:-1]:
        k,*data=line.split('\t')
        if k=='SEARCH': paths.append(data[0]);continue
        n,v=map(unquote,data)
        if k=='MODULE':
            need(n not in mapping,('duplicate',n))
            mapping[n]=v
        elif k=='RESOLVED':
            need(n not in deps,('duplicate resolved',n))
            deps[n]=v
        elif k=='IMPORT':edges[n].append(v)
        else:raise RuntimeError(('header tag',line))
    need(paths[:3]==list(map(str,PATHS)) and set(paths)==set(map(str,PATHS)),('search root',paths))
    need(list(mapping)==PLAN['order'],'header order')
    active={}
    for n,f in mapping.items():
        same(str(OUT/rel(n).with_suffix('.olean')),f,n)
        actual=set(edges[n]);d=PLAN['sources'][n]
        local=actual&mapping.keys()
        same(set(d['own']),local,('imports',n))
        need(set(d['imports'])<=actual and actual-set(d['imports'])<={'Init','Init.Prelude'},('unexpected import',n,sorted(actual^set(d['imports']))[:14]))
        active[n]=sorted(local)
    for n,path in deps.items():
        f=Path(path);r=rel(n).with_suffix('.olean')
        need(f.is_file() and f.resolve()==f,('deps',n,path))
        if n in mapping:same(f,OUT/r,n)
        else:need(f in (V/r,T/'lib/lean'/r),('lib',n,path))
    need(set(deps)=={k for children in edges.values() for k in children},'incomplete resolved set')
    span={n:sorted(reach([n],active)) for n in (ROOT,QUESTION,'Ruler170.WeightRule','Ruler170.FastSigns','Ruler170.FocusDetermination')}
    need(set(span[ROOT])==set(mapping) and len(span[QUESTION])==2731,'incomplete coverage')
    need(set(span[ROOT])-set(span[QUESTION])=={n for n,d in PLAN['sources'].items() if d['kind']=='arithmetic'},'arithmetic imports')
    put(log(tag+'.span','json'),dict(edges=active,closures=span,resolved=deps,search=paths))
    print('HEADER CLOSURES',{k:len(v) for k,v in span.items()},'resolved imports',len(deps),flush=True)
def original(tag):
    f=Path('FormalConjectures/ErdosProblems/170.lean')
    d=C/'work/sharp/route/statement'
    same(sha(d/f),PLAN['statement'],'pinned statement')
    need(not any(d.rglob('*.olean')),'upstream statement object not fresh')
    checked(tag,[BIN/'lean','-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',f.with_suffix('.olean'),f],cwd=d)
    s=readlog(tag)
    need((d/f.with_suffix('.olean')).is_file() and s.count('uses `sorry`')==3 and 'error:' not in s and 'sorryAx' not in s,'unexpected upstream outcome')
    raw=(d/f).read_text()
    region=raw[raw.index('/-- An $N$-perfect ruler'):raw.index('def erdos170.answer')]
    question=raw[raw.index('lemma erdos170 :'):].split(' := by',1)[0]
    for k in ('Limit','FocusQuestion'):
        a=(P/'Ruler170'/(k+'.lean')).read_text()
        need(a.count(region)==1 and a.count(question+' := by')==1,('changed definition or goal',k))
    put(log(tag+'.comparison','json'),dict(source=PLAN['statement'],objects={p.name:sha(p) for p in (d/f).parent.iterdir() if p.is_file()},
        question=question,definitions=hashlib.sha256(region.encode()).hexdigest(),outside_search_path=True))
def checkfile(tag,name,negative=False):
    f=checked_input(name)
    need(f.is_file(),f)
    flags=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    checked(tag,[BIN/'lean','-j1','-DElab.async=false',*flags,f.name],cwd=f.parent,custom={'ROOT':str(C)},expect=1 if negative else 0)
    s=readlog(tag)
    if negative:
        expect=get(C/'errors.json')[name]
        errors=re.findall(r'^'+re.escape(name)+r':(\d+):\d+: error: (.+)$',s,re.M)
        need([int(n) for n,_ in errors]==expect and s.count('error:')==len(expect) and all(
            re.search('mismatch|expected to have type',t,re.I) for _,t in errors),('wrong failure',name,errors))
        need('warning:' not in s and 'sorryAx' not in s and 'PANIC' not in s,name)
        for word in {'RouteNegative.lean':['False','True.intro'],'WeightAltered.lean':['False','StrictTests'],
                     'ExtraNegative.lean':['Erdos170.zero_only','restricted_lower','seven']}[name]:
            need(word in s,('wrong negative',name,word))
        print('REJECTED',name,expect,flush=True)
        return
    clean_text(s,name)
    if name.endswith('RouteSlot.lean'):
        need(s.count('SLOT TYPE ')==8 and s.count('SLOT VALUE ')==4 and
             re.findall(r'^SLOT REJECT RouteSlot\.(\w+)$',s,re.M)==['larger','missing','square','even','hypothesis']
             and s.strip().endswith('SLOT PASS 8 4 5'),'incomplete cross-check')
    elif name.endswith('RouteTypes.lean'):need(s.strip().endswith('EXPECTED PASS 112'),'incomplete types')
    elif name.endswith('RouteAudit.lean'):
        paths={};edges={}
        for line in s.splitlines():
            if line.startswith('PATH '):
                n,p=line[5:].split(' ',1)
                need(n not in paths and Path(p)==OUT/rel(n).with_suffix('.olean'),('wrong module path',line))
                paths[n]=p
            elif line.startswith('EDGE '):
                n,*ds=line[5:].split()
                need(n not in edges,('duplicate edge',n));edges[n]=ds
        old=get(S/'focus_manifest.json')['headers']
        need(s.strip().endswith('END_EDGES') and set(paths)==set(edges)==set(old),'primary modules')
        for n in old:same(set(edges[n]),set(old[n]),('primary headers',n))
    elif name=='WeightSpec.lean':need('Ruler170.Weights.integer_criterion' in s,'arithmetic spec')
    elif name=='ExtraTypes.lean':
        for k in ('Ruler170.Balanced.seven','Ruler170.Weights.determination','Ruler170.Question.erdos170'):need(k in s,k)
    elif name=='AuxArithmetic.lean':
        for k in ('Ruler170.Weights.improved','Ruler170.Arithmetic.certified'):need(k in s,k)
    elif name=='Axioms.lean':
        rows=printed_axioms(s)
        same([n for n,a in rows],ROOTS,'axioms coverage')
        need(s.strip().endswith(f'AXIOM LIST {len(ROOTS)}'),'incomplete axioms')
        put(log(tag+'.roots','json'),dict(rows))
        need(set().union(*(set(a) for _,a in rows))==STANDARD,'unexpected axiom total')
    else:raise ValueError(name)
GATES={'original':original,'headers':headers}
FILES={'arithmetic':'AuxArithmetic.lean','routeheads':'Ruler170/RouteAudit.lean','slot':'Ruler170/RouteSlot.lean','types':'Ruler170/RouteTypes.lean',
       'weights':'WeightSpec.lean','extra':'ExtraTypes.lean','axioms':'Axioms.lean',
       'typesbad':'RouteNegative.lean','weightsbad':'WeightAltered.lean','extrabad':'ExtraNegative.lean'}
if __name__=='__main__':
    lock=batchlock()
    prefix,*steps=sys.argv[1:]
    prerequisite()
    for step in steps:
        tag='gates/'+prefix+'-'+step
        if step in GATES:GATES[step](tag)
        elif step in FILES:checkfile(tag,FILES[step],step.endswith('bad'))
        elif step=='verify':check_build(prefix+'-verified')
        else:raise ValueError(step)
        put(log(tag+'.pass','json'),dict(when=utc(),which=step,tag=tag,ledger=sha(E/'compiled.ndjson'),
            proof=sha(E/'plan.json'),verification=sha(__file__),common=sha(B/'control.py'),supervisor=sha(B/'guard.py'),
            additions={v[0]:v[1] for v in REPLACEMENTS.values()},
            inputs=sha(E/'check-sources.json'),receipt=sha(E/(prefix+'-verified.json') if step=='verify' else log(tag,'json'))))
        print('PASS',step,flush=True)
