"""Body-reference paths in the current export, distinct from import and type edges.

The signed proof obligations are checked separately with the official CLI and
Nanoda.  A body edge is a syntactic occurrence in the compiled expression. This
is neither proof minimization nor a claim of logical necessity.
"""
from external import *
from collections import deque
D='Erdos170.erdos170.'
L='Ruler170.Focus.Lite.'
X='Ruler170.Localization.Drift.'
Y='Ruler170.Exact.Short.'
Q='Ruler170.Question.'
W='Ruler170.Weights.'
R='SparseRulers.Reference.'
K='Ruler170.Rapid.Construct.'
J='Ruler170.Jets.'
VRES='Ruler170.Enclose.verified_residuals'
COVER=L+'Path.Cover.complete'
GIVEN=(D+'restricted_lower',Y+'selected','Ruler170.Stationary.Solution.h_top',Q+'erdos170')
JJ=('h_first','v_transpose','p_tangent','v_edge','h_left','v_left','p_left','h_before','form_weight')
# Explicit body occurrences to test separately from transitive reach.
IMMEDIATE={
 Q+'erdos170':[Q+'minimum_eq',D+'restricted_limit'],
 D+'restricted_limit':['Erdos170.target_eq',D+'restricted_constant',R+'tendsto_ruler_minimum'],
 'Erdos170.target_eq':['Erdos170.minimum_eq'],
 D+'restricted_constant':[R+'rulerConstant_eq_inf',D+'restricted_minimum'],
 D+'restricted_minimum':[D+'restricted_profile',D+'restricted_lower'],
 D+'restricted_profile':[Y+'selected','Ruler170.Profile.feasible','Ruler170.Profile.window'],
 D+'restricted_lower':[D+'marked_lower',L+'to_five',COVER],
 D+'marked_lower':[D+'five_lower',X+'local_exclusion'],
 D+'five_lower':[X+'AtFive.exclude',VRES],
 X+'AtFive.exclude':[X+'mark_counterexample'],
 X+'local_exclusion':['Ruler170.FinitePoly.Tiny.all_filters'],
 Y+'selected':[VRES],VRES:[J+n for n in JJ],
 D+'minimizers':[D+'restricted_equality','Ruler170.Reduction.reflect_feasible'],
 D+'restricted_equality':[D+'equality_from_cover',COVER],
 D+'lower_by_rigidity':[D+'lower_of_rigidity',COVER],
 D+'effective_limit':[D+'restricted_iff',K+'value_iff_error'],
 K+'value_iff_error':[K+'calculate_error'],
 K+'calculate_error':[K+'once_eq',K+'accepted'],
 W+'determination':[W+'rule',*GIVEN],W+'limit':[W+'determination'],
 W+'integer_criterion':[W+'determination'],W+'elementary':[W+'determination'],
 W+'rule':[W+'improved',W+'identifies',W+'series'],
}
WALKS={
 Q+'erdos170':[R+'rulerConstant_le_mass',R+'measure_of_ruler','SparseRulers.feasible_to_rulers',
                R+'eventually_product',X+'complete_mass','Ruler170.Reduction.perturb',
                'Ruler170.FinitePoly.Tiny.tiny_rows',*IMMEDIATE[VRES]],
 D+'restricted_lower':[COVER,X+'mark_counterexample',X+'local_exclusion'],
 D+'restricted_equality':[L+'Closed.rigid',L+'Closed.locate','Ruler170.Affine.Spill.Reserve.rigid_tail'],
 D+'lower_by_rigidity':[X+'complete_mass',D+'midpoint'],
 D+'effective_limit':[K+'calculate_error',D+'restricted_limit'],
 W+'rule':[W+'minimum_double',W+'Valid.feasible',W+'Rounds.valid'],
}
def bfs(graph,root):
    pred={root:None};queue=deque([root])
    while queue:
        current=queue.popleft()
        for v in graph.get(current,()):
            if v not in pred:
                pred[v]=current;queue.append(v)
    return pred
def trail(pred,n):
    if n not in pred:return None
    acc=[]
    while n is not None:acc.append(n);n=pred[n]
    return acc[::-1]
def paths(edges):
    result={};missing=[]
    for n,targets in IMMEDIATE.items():
        for v in targets:
            if v not in edges.get(n,()):missing.append(('immediate',n,v))
    for n,targets in WALKS.items():
        pred=bfs(edges,n)
        result[n]={v:trail(pred,v) for v in targets}
        missing.extend(('path',n,v) for v in targets if result[n][v] is None)
    return result,missing
def positive_control():
    clean={k:list(v) for k,v in IMMEDIATE.items()}
    for k,v in WALKS.items():clean.setdefault(k,[]).extend(v)
    need(not paths(clean)[1],'positive fixture')
    n=D+'restricted_lower';target=L+'to_five'
    clean[n].remove(target)
    need(('immediate',n,target) in paths(clean)[1],'missing body rejected')
    # A type reference and a cycle do not create a proof path.
    need(trail(bfs({'a':['b'],'b':['a']},'a'),'c') is None,'graph closure')
def check_locked(ex,token):
    packet,table,binding=aligned(ex)
    folder=tree(binding['graph'])
    owners={};kinds={};cnt=Counter()
    for line in (folder/'nodes.tsv').read_text().splitlines():
        n,m,k=line.split('\t')
        need(n not in owners,n)
        owners[n]=unquote(m);kinds[n]=k
        cnt[unquote(m)]+=1
    same(len(owners),table['declarations'],'nodes')
    need(set(ROOTS)<=set(owners),'roots missing')
    body=defaultdict(list);roles=Counter()
    with (folder/'edges.tsv').open() as f:
        for line in f:
            n,role,c=line.rstrip('\n').split('\t')
            need(n in owners and c in owners,('bad edge',n,c))
            roles[role]+=1
            if role=='value':body[n].append(c)
    for es in body.values():es.sort()
    trace,issues=paths(body)
    leafs={L+'Path.'+m.split('FocusRun')[-1]+'.run' for m in PLAN['order'] if m.startswith('Ruler170.FocusRun')}
    canopy=bfs(body,COVER)
    need(len(leafs)==594,'wrong number of FocusRun packets')
    for name in sorted(leafs-canopy.keys()):issues.append(('unseen packet',COVER,name))
    body_fields={n:sorted(body[n]) for n in IMMEDIATE}
    for _,n,v in issues[:8]:
        print('MISSING',n,v,'type',kinds.get(v),'immediate',list(filter(lambda k:k.startswith(('Ruler170.','Erdos170.','SparseRulers.')),body[n]))[:18],flush=True)
    by_module={n:cnt[n] for n in PLAN['order']}
    unseen=sorted(n for n,v in by_module.items() if not v)
    put(BASE/('body-paths-'+token+'.json'),dict(when=utc(),body_only=True,immediate=IMMEDIATE,
        direct=body_fields,walks=trace,issues=issues,roles=roles,packets=len(leafs&canopy.keys()),
        per_module=by_module,no_reached_declaration=unseen,root_owners={n:owners[n] for n in ROOTS},
        graph=sha(BASE/('aligned-'+ex+'.json')),nodes=table['tables']['nodes.tsv'],edges=table['tables']['edges.tsv'],
        stream=sha(packet),proof=sha(E/'built.json'),program=sha(__file__)))
    need(not issues,('body dependency gaps',len(issues)))
    print('BODY PASS',sum(map(len,IMMEDIATE.values())),sum(map(len,WALKS.values())),len(leafs),
          len(by_module)-len(unseen),'of',len(by_module),flush=True)
if __name__=='__main__':
    positive_control()
    if sys.argv[1:]==['fixture']:print('BODY FIXTURE PASS')
    else:
        lock=batchlock()
        prerequisite()
        check_locked(*sys.argv[1:])
