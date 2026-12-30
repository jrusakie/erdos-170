"""Generate read-only checks beside the proof. Only their inputs are staged now."""
from guard import *
import ast
C=B/'checks'
U=C/'lean'
D=C/'python'
D.mkdir(exist_ok=True)
plan=get(E/'plan.json')
def write(f,s):
    if not f.exists():
        with f.open('x') as out:out.write(s)
    need(f.read_text()==s,('file differs',f))
def defs(n,functions):
    code=(S/n).read_text()
    return '\n\n'.join(ast.get_source_segment(code,x) for x in ast.parse(code).body
                    if isinstance(x,ast.FunctionDef) and x.name in functions)+'\n'
def text(n):return (S/n).read_text()
def here(n):return (U/n).read_text()
write(C/'modules.txt',''.join(n+'\n' for n in plan['order']))
write(U/'WeightSpec.lean',text('lean/WeightSpec.lean'))
spec=[tuple(k.split('\t')) for k in (C/'focus_targets.tsv').read_text().splitlines()]
need(len(spec)==112 and spec==re.findall(r'^-- (closed|theorem|def) (\S+)$',here('Ruler170/RouteTypes.lean'),re.M),'types list')
need(re.findall(r'^  @(\S+)$',here('Ruler170/RouteTypes.lean'),re.M)==[v for k,v in spec],'types coverage')
weights=(C/'weight_targets.txt').read_text().splitlines()
need(len(weights)==31 and get(S/'route/wsave1.snapshot.json')['roots']==weights,'31 arithmetic targets')
for i,name in enumerate(weights):
    spec.append(('def' if 8<=i<23 else 'theorem',name))
for k in ('determination','limit','elementary','integer_criterion'):
    spec.append(('closed' if k in ('determination','limit') else 'theorem','Ruler170.Weights.'+k))
for k,names in [
 ('closed','Ruler170.Balanced.seven Ruler170.Enclose.verified_residuals Ruler170.Localization.Drift.local_exclusion SparseRulers.Reference.tendsto_ruler_minimum SparseRulers.Reference.rulerConstant_eq_inf'),
 ('def','SparseRulers.IsRuler SparseRulers.Reference.F SparseRulers.Reference.feasibleMasses'),
 ('theorem','Erdos170.membership Erdos170.endpoints Erdos170.minimum_eq Erdos170.zero_only Erdos170.target_eq SparseRulers.feasible_to_rulers SparseRulers.Reference.eventually_product SparseRulers.Reference.rulerConstant_le_mass SparseRulers.Reference.measure_of_ruler Ruler170.Focus.Lite.to_five Erdos170.erdos170.marked_lower Ruler170.Stationary.Solution.h_top')]:
    spec.extend((k,n) for n in names.split())
spec.extend([('closed','Ruler170.value_eq'),('closed','Ruler170.Arithmetic.formula'),('theorem','Ruler170.Arithmetic.certified')])
need(len({n for k,n in spec})==len(spec),'duplicate specification')
write(C/'roots.tsv',''.join(k+'\t'+n+'\n' for k,n in spec))
write(U/'Axioms.lean','import Ruler170.WeightLimit\n'+''.join(f'#check @{n}\n#print axioms {n}\n' for k,n in spec)+f'#eval IO.println "AXIOM LIST {len(spec)}"\n')
# All adversarial changes are confined to tests, never to the proof.
neg=here('Ruler170/RouteTypes.lean')
expected={}
spots=[]
for name,body in [('restricted_lower','@id (False → Lower Short.answer) (fun _ => @Erdos170.erdos170.restricted_lower)'),('lower_by_rigidity','True.intro')]:
    line='  @Erdos170.erdos170.'+name+'\n'
    need(neg.count(line)==1,name)
    spots.append(neg[:neg.index(line)].count('\n')+1)
    neg=neg.replace(line,'  '+body+'\n')
write(U/'RouteNegative.lean',neg)
expected['RouteNegative.lean']=spots
mutator=defs('weight_spec.py',['changes'])
write(D/'weights_negative.py',mutator)
scope=dict(need=need)
exec(compile(mutator,'weights_negative.py','exec'),scope)
bad,spots=scope['changes'](here('WeightSpec.lean'))
need(len(spots)==6,'six arithmetic controls')
write(U/'WeightAltered.lean',bad)
expected['WeightAltered.lean']=spots
q=here('ExtraTypes.lean')
bads=[]
for original,wrong,reference in [
    ('Arithmetic.u 7 = 200','Arithmetic.u 7 = 199','  @Ruler170.Balanced.seven'),
    ('A = {0} :=','A = ∅ :=','@Erdos170.zero_only'),
    ('∀ μ : Measure ℝ, IsFiniteMeasure μ →\n    measureCondition μ → Question.erdos170.answer','∀ μ : Measure ℝ, IsFiniteMeasure μ →\n    Question.erdos170.answer','@Erdos170.erdos170.restricted_lower')]:
    need(q.count(original)==1 and q.count(reference)==1,original)
    q=q.replace(original,wrong)
    bads.append(reference)
expected['ExtraNegative.lean']=sorted(q[:q.index(t)].count('\n')+1 for t in bads)
write(U/'ExtraNegative.lean',q)
write(C/'errors.json',json.dumps(expected,sort_keys=True,indent=2)+'\n')
# Keep the existing graph and kernel rejection checks, with the full import and no custom replay mode.
lean=here('FocusAudit.lean')
graph=lean[:lean.index('/-- Replay into an empty environment.')]+lean[lean.index('/-- The kernel accepts an exact copy'):lean.index('  else if mode == "replay"')]+'''  else fail s!"unknown mode {mode}"

end FocusAudit

def main (args : List String) : IO Unit := do
  let [mode,spec,out] := args | throw (IO.userError "mode, list, directory")
  FocusAudit.run mode spec out
'''
graph=graph.replace('import Lean.Replay\n','').replace('module := `Ruler170.FocusQuestion','module := `Ruler170.WeightLimit')
need('.replay ' not in graph and 'module := `Ruler170.WeightLimit' in graph,'graph-only')
graph=graph.replace('`Erdos170.erdos170.effective_limit] do',
    '`Erdos170.erdos170.effective_limit,\n      `Ruler170.Balanced.seven,`Ruler170.Arithmetic.formula,`Ruler170.Arithmetic.certified,\n      `Ruler170.value_eq,`Ruler170.Weights.determination,`Ruler170.Weights.limit,\n      `Ruler170.Weights.elementary,`Ruler170.Weights.integer_criterion] do')
need('`Ruler170.Weights.integer_criterion] do' in graph,'mandatory arithmetic roots')
write(U/'UnionAudit.lean',graph)
for file in ('focus_graph.py','route_match.py','tree_inventory.py'):
    content=text(file).replace("HERE/'lean/Ruler170'","HERE.parents[1]/'project/Ruler170'")
    write(D/file,content)
# The exporter output comes only from this run. Keep both term comparisons and mutations.
helpers=defs('route_check.py',{'negative','check_success','check_axioms','check_types','page_error','controls'})
helpers=helpers.replace("HERE/'lean/Ruler170/FocusRunS13P000.lean'","HERE.parents[1]/'project/Ruler170/FocusRunS13P000.lean'")
helpers=helpers.replace('data=evidence(packet)',"data=json.loads(packet.with_suffix('.checked.json').read_text())\n    need(digest(packet)==data['hash'],'packet changed')")
write(D/'mutations.py','from decimal import Decimal\nimport re,json,hashlib,focus_graph as graph\nfrom pathlib import Path\nHERE=Path(__file__).resolve().parent\nneed=graph.require\n'+defs('route_check.py',{'digest'})+helpers)
idx=text('route_index.py')
idx=idx[:idx.index('def run(packet,dir):')]+'''def run(packet,dir):
    checked=json.loads(packet.with_suffix('.checked.json').read_text())
    target=checked['hash']
    total=checked['declarations']
    scope=digest(HERE.parents[1]/'evidence'/'plan.json')
    need(checked['scope']==scope and checked['packet']==packet.name,'different sources')
'''+idx[idx.index('    with ExitStack() as group:'):idx.index("if __name__=='__main__':")]
idx=idx.replace('    if pilot:\n        index,where=idx.mutation','    if idx.mutation is not None:\n        index,where=idx.mutation')
idx=idx.replace("PILOT=HERE/'focuscheck_s13b.ndjson'","")
write(D/'route_index.py',idx)
for f in D.glob('*.py'):compile(f.read_text(),str(f),'exec')
staged={str(p.relative_to(B)):sha(p) for p in C.rglob('*') if p.is_file()}
write(E/'check-sources.json',json.dumps(dict(files=staged,plan=sha(E/'plan.json'),work={f:sha(S/f) for f in ('focus_graph.py','route_match.py','tree_inventory.py','route_index.py','route_check.py','weight_spec.py','lean/WeightSpec.lean')}),sort_keys=True,indent=2)+'\n')
print('Prepared',len(staged),'checks inputs.',len(spec),'roots,',sum(k!='def' for k,n in spec),'paired rejection tests.',expected)
