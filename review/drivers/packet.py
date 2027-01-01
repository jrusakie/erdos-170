"""Cross-check a NEW leanexport stream with the closure extracted in the same build."""
from control import *
sys.path.insert(0,str(C/'python'))
import focus_graph as graph, route_match, route_index, mutations as mu
from collections import Counter
WEIGHTS=(C/'weight_targets.txt').read_text().splitlines()
BASE='Ruler170.Weights.'
END=[BASE+n for n in ('determination','limit','elementary','integer_criterion')]
FOUR={'Erdos170.erdos170.restricted_lower','Ruler170.Exact.Short.selected','Ruler170.Stationary.Solution.h_top','Ruler170.Question.erdos170'}
APPLIED=FOUR|{'Ruler170.Question.F','Ruler170.Exact.Short.answer',BASE+'rule'}
SEVEN='Ruler170.Balanced.seven'
KIND={n:'def' if k=='def' else 'thm' for k,n in CLASS}
def normalize(n):return route_match.plain(n)
def validate_list(rows):
    names={}
    for k,n in rows:
        graph.require(k in ('theorem','closed','def') and n not in names and n,('duplicate or invalid target',k,n))
        names[n]='def' if k=='def' else 'thm'
    graph.require(set(names)==set(KIND),('missing target',sorted(set(KIND)-set(names))[:6]))
    graph.require(rows==CLASS,'target order or class changed')
    return names
def basic_controls():
    same(validate_list(CLASS),KIND,'roots')
    for n in ('Ruler170.Question.erdos170','Erdos170.erdos170.restricted_lower',SEVEN,*END):
        mu.negative('omission '+n,lambda:validate_list([r for r in CLASS if r[1]!=n]),'missing target')
    mu.negative('seven substituted',lambda:validate_list([(k,'Ruler170.Balanced.third' if n==SEVEN else n) for k,n in CLASS]),'missing target')
    mu.negative('duplicate',lambda:validate_list(CLASS+CLASS[:1]),'duplicate or invalid')
    mu.negative('order',lambda:validate_list(CLASS[::-1]),'target order')
    mu.check_success('Checked 1006 declarations with no errors\n',1006)
    for txt in ('','Checked 1005 declarations with no errors','Checked 1006 declarations with no'):
        mu.negative('checker output',lambda:mu.check_success(txt,1006),'salida inesperada')
    mu.negative('extra axiom',lambda:mu.check_axioms(STANDARD|{'sorryAx'}),'axiomas inesperados')
    mu.negative('circular',lambda:graph.independent_definition(graph.CALC+'calculate',{'SparseRulers.Reference.rulerConstant'}),'definición circular')
    mu.negative('hidden selection',lambda:graph.independent_definition(graph.SHORT+'answer',{graph.MODEL+'number'}),'definición circular')
    mu.negative('reader depends on tape',lambda:graph.independent_definition(graph.CALC+'guarded',{graph.CALC+'tape'}),'lector depende del proponente')
    mu.negative('missing program',lambda:graph.independent_definition(graph.CALC+'calculate',{graph.CALC+'calculate'}),'propuesta')
    mu.negative('wrong kind',lambda:mu.check_types({'n':'def'},{'n':'thm'}),'tipo de declaración')
    print('STATIC CONTROLS PASS',len(ROOTS),len(WEIGHTS),len(END))
def weight_controls(t,ids):
    generic=t.reach([ids[x] for x in WEIGHTS])
    main=t.reach([ids[x] for x in ROOTS[:112]])
    total=t.reach([ids[x] for x in ROOTS])
    need(total==set(ids),'unreachable extra declarations')
    need(not any(n.startswith(('Ruler170.Question.','Ruler170.Exact.Short.','Ruler170.Focus.',
        'Erdos170.','Ruler170.Rapid.')) for n in generic),'generic uses solution')
    for name in ('minimum','simple','term','answer'):
        touched=t.reach([ids[BASE+name]])
        bad={n for n in touched if n.startswith(('Ruler170.','SparseRulers.','Erdos170.')) and not n.startswith(BASE)}
        need(not bad,('weight computation not independent',name,sorted(bad)[:8]))
        need({BASE+s for s in ('words','minimum','Valid','Ordered','tally','pairs')}<=touched,name)
    rule=t.reach([ids[BASE+'rule']])
    for n in ('minimum_double','improved','off_diagonal','integral_phi','series','identifies','Valid.feasible','Rounds.valid'):
        need(BASE+n in rule,('missing lemma',n))
    need(FOUR<=main and BASE+'rule' in generic and not set(END)&(main|generic),'application gap')
    need(SEVEN in total and SEVEN not in main,'seven accounting')
    for n in ('Ruler170.Arithmetic.formula','Ruler170.Arithmetic.certified','Ruler170.value_eq'):
        need(n in total and 'Ruler170.value' in t.reach([ids[n]]),('missing digit bridge',n))
    need({'Ruler170.Arithmetic.u','Ruler170.Arithmetic.delta'} <= t.reach([ids[SEVEN]]),'digit definitions')
    direct={}
    for pos,name in enumerate(END):
        q=ids[name]
        t_id,v,_,_=t.frames[q]
        deps={t.names[i] for i in t.dependencies[q]}
        need(deps<=(main|generic|set(END[:pos])),('gap',name,sorted(deps-(main|generic|set(END[:pos])))[:12]))
        direct[name]=sorted(t.names[i] for i in t.refs([v]))
    same(set(direct[END[0]]),APPLIED,'specialization')
    for n,field in zip(END[1:],('limit','elementary','criterion'),strict=True):
        need({END[0],BASE+'Evaluation.'+field}<=set(direct[n]),('projection',n))
    # Make the mathematical distinction between the marked lower bound and rigidity auditable.
    new=t.reach([ids['Ruler170.Question.erdos170']])
    for n in ('Ruler170.Question.minimum_eq','Erdos170.minimum_eq','Erdos170.target_eq',
              'SparseRulers.Reference.eventually_product','SparseRulers.Reference.rulerConstant_le_mass',
              'Ruler170.Enclose.verified_residuals','Ruler170.Localization.Drift.local_exclusion','Ruler170.Focus.Lite.to_five'):
        need(n in new,('not used',n))
    need(SEVEN not in new,'legacy recurrence in primary proof')
    for n in ('Erdos170.erdos170.restricted_equality','Erdos170.erdos170.minimizers'):
        path=t.reach([ids[n]])
        need(graph.DRIFT+'complete_mass' not in path,('mass filling in unperturbed equality',n))
        need(not path & (graph.MARKING | {'Erdos170.erdos170.restricted_lower'}),('changed competitor',n))
    for obj in ('Ruler170.Rapid.Construct.calculate','Ruler170.Exact.Short.answer','Ruler170.Contact.Shape','Ruler170.Contact.costs'):
        nodes=t.reach([ids[obj]])
        need(not nodes&{'Erdos170.F','Ruler170.Question.F','SparseRulers.Reference.F','SparseRulers.Reference.rulerConstant','Ruler170.Weights.minimum'},('circularity',obj))
    return dict(main=len(main),generic=len(generic),common=len(main&generic),applications=direct,union=len(total),
                extra=sorted(total-(main|generic|set(END))),question=len(new),seven=len(t.reach([ids[SEVEN]])))
def pair(packet,folder,axfile):
    lean={};mods={}
    for line in (folder/'nodes.tsv').read_text().splitlines():
        p,m,k=line.split('\t');n=normalize(p)
        need(n not in lean,('duplicate',n))
        lean[n]='inductive' if k in ('ind','rec','ctor') else k
        mods[n]=m
    mu.check_types(lean,KIND)
    mu.check_axioms(n for n,v in lean.items() if v=='axiom')
    same((folder/'local.txt').read_text().splitlines(),ROOTS,'roots from graph')
    t=graph.report(packet,ROOTS)
    mu.check_axioms(t.axioms)
    result={t.names[i]:k for i,k in t.kind.items()}
    ids={t.names[i]:i for i in t.kind}
    need(result==lean,('inventory mismatch',len(result),len(lean),sorted(set(result)^set(lean))[:10]))
    same(mods[SEVEN],'Ruler170.FastSigns','seven owner')
    need(all(mods[n]==ROOT for n in END),'arithmetic owners')
    w=weight_controls(t,ids)
    refs=route_match.dependencies(t,folder)
    pairs=route_match.pairs(packet,t,folder,ROOTS)
    need(t.control is not None,'missing control section')
    offset,count,literals=t.control
    need(set(literals)=={'True.intro','False'} and 0<offset<64*2**20,('no mutation point',t.control))
    for role,term in [('type','False'),('value','True.intro')]:
        mu.negative(role,lambda:route_match.pairs(packet,t,folder,ROOTS,('Ruler170.Question.erdos170',role,literals[term])),'expresiones distintas')
    # Also prove that a missing *actual* declaration invalidates the inventory.
    drop={n:k for n,k in result.items() if n!=SEVEN}
    mu.negative('actual missing seven',lambda:mu.check_types(drop,KIND),'tipo de declaración')
    printed=get(axfile)
    need(set(printed)==set(ROOTS),'axiom names')
    table={}
    for n in ROOTS:
        nodes=t.reach([ids[n]])
        same(set(printed[n]),t.axioms&nodes,('transitive printed axioms',n))
        table[n]=dict(owner=mods[n],kind=KIND[n],count=len(nodes),axioms=sorted(t.axioms&nodes))
    put(folder/'coverage.json',table)
    # A historical digest is a comparison only. No historical object or stream is loaded.
    first=hashlib.sha256();left=1376601314
    with packet.open('rb') as f:
        while left:
            buf=f.read(min(2**20,left))
            need(buf,'short stream')
            first.update(buf);left-=len(buf)
    prev=first.hexdigest()=='f1180cd0ff2466539be7a9ad6b07e983dd479409c534d360bbcb4b781d899efa'
    data=dict(declarations=len(lean),expressions=len(t.offset),references=refs,terms=pairs,prefix=[offset,count,literals],
              scope=sha(E/'plan.json'),ledger=sha(E/'compiled.ndjson'),hash=t.sha256,packet=packet.name,
              graph=str(folder),tables={k:sha(folder/k) for k in ('edges.tsv','local.txt','terms.ndjson','roots.ndjson','nodes.tsv','coverage.json')},
              roots=ROOTS,root_hash=sha(C/'roots.tsv'),aggregate=w,main_prefix_matches=prev,main_prefix_digest=first.hexdigest(),
              code={f.name:sha(f) for f in [Path(__file__),*(C/'python').glob('*.py')]})
    put(packet.with_suffix('.checked.json'),data)
    mu.controls(packet)
    print('PAIR PASS',len(lean),len(t.offset),refs,pairs,'main',w['main'],'generic',w['generic'],'seven',w['seven'],'old prefix',prev)
if __name__=='__main__':
    mode,*args=sys.argv[1:]
    if mode=='controls':basic_controls()
    elif mode=='pair':pair(*(Path(k) for k in args))
    elif mode=='index':
        packet,dir=map(Path,args);dir.mkdir()
        route_index.run(packet,dir)
    else:raise ValueError(mode)
