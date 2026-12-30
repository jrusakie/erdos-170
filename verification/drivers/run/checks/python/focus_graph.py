"""Cotejo de dependencias del NDJSON de lean4export 3.1.0, para GOLD 170.

Resume el alcance de cada conclusión, siguiendo tanto los tipos como
los valores y los términos de prueba. Lee el mismo flujo que Nanoda.
Este informe no efectúa la comprobación lógica de los términos.
"""
from array import array
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
E = 'Erdos170.erdos170.'
LITE = 'Ruler170.Focus.Lite.'
PATH = LITE+'Path.'
Q = 'Ruler170.Question.'
DRIFT = 'Ruler170.Localization.Drift.'
SHORT = 'Ruler170.Exact.Short.'
CALC = 'Ruler170.Rapid.Construct.'
PRIMITIVE = {'Ruler170.value', E+'answer', E+'candidate', E+'candidate_value',
             E+'minimum', 'Erdos170.erdos170'}
MARKING = {DRIFT+'mark_counterexample', DRIFT+'local_exclusion',
           'Ruler170.Reduction.perturb', LITE+'to_five', LITE+'origin'}
RIGIDITY = {LITE+'Closed.locate', LITE+'placed_origin', E+'equality_from_cover',
            'Ruler170.Affine.Spill.Reserve.rigid_tail', LITE+'Closed.rigid'}
MODEL='Ruler170.Stationary.'
EVAL=('Ruler170.Rapid.', 'Ruler170.Portable.', SHORT)

def independent_definition(name,points):
    """La selección por ecuaciones y los algoritmos no consultan F ni el óptimo."""
    functions=name.startswith(EVAL)
    if not (functions or name.startswith((MODEL,'Ruler170.Contact.')) or name==Q+'erdos170.answer'):
        return
    forbid=PRIMITIVE | {MODEL+'number','Ruler170.Enclose.verified_residuals',
                       E+'restricted_lower',E+'restricted_limit',PATH+'Cover.complete'}
    if functions:
        forbid.update({MODEL+'Value',MODEL+'Solution',MODEL+'mass','Ruler170.Contact.costs'})
    if name not in {SHORT+'answer',Q+'erdos170.answer'}:
        forbid.add(SHORT+'answer')
    foreign={x for x in points if x.startswith(('SparseRulers.','Erdos170.',Q)) and x!=name}
    require(not (foreign | (points & forbid)),('definición circular',name,sorted(foreign | (points & forbid))[:12]))
    if name in {SHORT+'answer',Q+'erdos170.answer'}:
        needed={SHORT+k for k in ('answer','term','bit','entry','seed','input')}
        needed.update({'Ruler170.Exact.numberAt','Ruler170.Exact.compute','Ruler170.Exact.center'})
        require(needed<=points,('serie',name,sorted(needed-points)))
    if name in {CALC+k for k in ('calculate','once','padded','tape')}:
        needed={CALC+k for k in ('once','preparedWith','useState','runTrial','iterateQ')}
        needed.update({SHORT+'input','Ruler170.Exact.Elimination.run','Ruler170.Exact.center',
                       'Ruler170.Exact.Moving.pair'})
        require(needed<=points,('propuesta',name,sorted(needed-points)))
    if name in {CALC+'guarded',CALC+'checkTape','Ruler170.Portable.Codec.evaluate'}:
        other={SHORT+'input',CALC+'once',CALC+'calculate',CALC+'tape',CALC+'trials'}
        require(not (points & other),('lector depende del proponente',name,sorted(points & other)))

def require(p, info):
    if not p:
        raise ValueError(info)

class Terms:
    """Arcos positivos a subexpresiones. Los negativos designan constantes."""
    def __init__(self):
        self.x, self.y, self.stamp = array('i',[0]),array('i',[0]),array('I',[0])
        self.let = {}
        self.names = ['']
        self.ids = {}
        self.kind, self.dependencies, self.axioms = {}, {}, set()
        self.control = None
        self.literals = {}
        self.offset = array('Q')
        self.universes = [0]
        self.parts = [None]
        self.frames = {}
        self.strings = set()
        self.sha256 = None
        self.tick = 0

    def name(self,row):
        n = row['in']
        require(n==len(self.names),('in',n))
        item = row.get('str') or row['num']
        self.parts.append((item['pre'],item['str'] if 'str' in item else item['i']))
        parent = self.names[item['pre']]
        label = item['str'] if 'str' in item else str(item['i'])
        s = parent+'.'+label if parent else label
        self.names.append(s)
        if s in ('Nat','Char.ofNat','String','String.ofList','List.nil','List.cons'):
            self.ids[s] = n

    def path(self,n):
        pieces=[]
        while n:
            p,x=self.parts[n]
            require(0<=p<n,n)
            pieces.append(x)
            n=p
        return pieces[::-1]

    def level(self,row):
        i=row['il']
        require(i==len(self.universes),('level',i))
        if 'param' in row:
            v=['param',self.path(row['param'])]
        elif 'succ' in row:
            v=['succ',self.universes[row['succ']]]
        else:
            tag='max' if 'max' in row else 'imax'
            a,b=row[tag]
            v=[tag,self.universes[a],self.universes[b]]
        self.universes.append(v)

    def expr(self,row):
        k = row['ie']+1
        require(k==len(self.x),('ie',k))
        a=b=0
        if 'app' in row:
            t = row['app']
            a,b = t['fn']+1,t['arg']+1
        elif 'const' in row:
            a = -row['const']['name']
            if self.names[-a] in ('False','True.intro') and not row['const']['us']:
                self.literals[self.names[-a]]=k-1
        elif 'forallE' in row or 'lam' in row or 'letE' in row:
            t = row.get('forallE') or row.get('lam') or row['letE']
            a,b = t['type']+1,t['body']+1
            if 'value' in t:
                self.let[k] = t['value']+1
                require(self.let[k]<k, ('letE',k))
        elif 'proj' in row:
            t=row['proj']
            a,b = -t['typeName'],t['struct']+1
        elif 'natVal' in row:
            a = -self.ids['Nat']
        elif 'strVal' in row:
            self.strings.add(k)
            a,b = -self.ids['Char.ofNat'],-self.ids['String.ofList']
        elif 'mdata' in row:
            a = row['mdata']['expr']+1
        elif 'sort' not in row and 'bvar' not in row:
            raise ValueError(('expresión',row.keys()))
        require(a<k and b<k,('orden',k))
        self.x.append(a)
        self.y.append(b)
        self.stamp.append(0)

    def refs(self, roots):
        x,y,let,stamp = self.x,self.y,self.let,self.stamp
        self.tick+=1
        tick = self.tick
        seen = set()
        stack = [i+1 for i in roots]
        while stack:
            i=stack.pop()
            if i<0:
                seen.add(-i)
            elif i and stamp[i]!=tick:
                stamp[i]=tick
                stack.append(x[i])
                stack.append(y[i])
                if i in let:
                    stack.append(let[i])
                if i in self.strings:
                    seen.update(self.ids[n] for n in ('String','List.nil','List.cons'))
        return seen

    def register(self,n,kind,deps):
        require(n not in self.kind,('duplicada',self.names[n]))
        self.kind[n]=kind
        self.dependencies[n]=tuple(deps)
        if kind=='axiom':
            self.axioms.add(self.names[n])

    def decl(self,row):
        ((kind,obj),)=row.items()
        if kind=='inductive':
            # Una familia de inductivos, constructores y recursores
            # constituye una única declaración indivisible del núcleo.
            block = obj['types']+obj['ctors']+obj['recs']
            expr = [b['type'] for b in block]
            for rec in obj['recs']:
                expr.extend(q['rhs'] for q in rec['rules'])
            dep = self.refs(expr)
            dep.update(b['name'] for b in block)
            for b in block:
                require(not b.get('isUnsafe'),b['name'])
                self.frames[b['name']]=(b['type'],None,tuple(b['levelParams']),
                                         tuple(r['rhs'] for r in b.get('rules',())))
                self.register(b['name'],kind,dep)
        else:
            require(kind in ('def','thm','axiom','opaque','quot'),kind)
            require(not obj.get('isUnsafe') and obj.get('safety')!='unsafe',obj['name'])
            expr=[obj['type']]
            if kind in ('def','thm','opaque'):
                expr.append(obj['value'])
            self.frames[obj['name']]=(obj['type'],obj.get('value'),tuple(obj['levelParams']),())
            self.register(obj['name'],kind,self.refs(expr))

    def read(self,packet):
        h=hashlib.sha256()
        with packet.open('rb') as f:
            first=next(f)
            h.update(first)
            info=json.loads(first)['meta']
            require(info['lean']['githash']=='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9',info)
            require(info['format']['version']=='3.1.0',info)
            pos=len(first)
            for raw in f:
                before=pos
                pos+=len(raw)
                h.update(raw)
                row=json.loads(raw)
                if 'ie' in row:
                    self.offset.append(before)
                    self.expr(row)
                elif 'in' in row:
                    self.name(row)
                elif 'il' in row:
                    self.level(row)
                else:
                    self.decl(row)
                    if 'thm' in row and self.names[row['thm']['name']]==PATH+'Section13.paidS13':
                        self.control=(before,len(self.kind),self.literals.copy())
        for k,r in self.dependencies.items():
            for n in r:
                if n not in self.kind:
                    raise ValueError(('referencia',self.names[k],self.names[n]))
        require(self.axioms <= STANDARD, self.axioms)
        self.sha256=h.hexdigest()
        print(self.sha256,packet.name,packet.stat().st_size)
        print('Expresiones',len(self.x)-1,'declaraciones',len(self.kind),
              dict(Counter(self.kind.values())),'axiomas',sorted(self.axioms))
        labels = {self.names[n]:n for n in self.kind}
        require(len(labels)==len(self.kind),'Dos nombres con la misma representación')
        return labels

    def reach(self,start):
        seen = set()
        todo = list(start)
        while todo:
            k = todo.pop()
            if k not in seen:
                seen.add(k)
                todo.extend(self.dependencies[k])
        return {self.names[k] for k in seen}

def report(packet,roots):
    terms = Terms()
    labels = terms.read(packet)
    total=set()
    detailed=None
    for name in roots:
        points = terms.reach([labels[name]])
        total.update(points)
        if terms.kind[labels[name]]=='def':independent_definition(name,points)
        print(name,len(points),'axiomas',sorted(terms.axioms & points))
        if name in {E+'restricted_lower', E+'lower_by_rigidity', E+'restricted_equality',
                    E+'restricted_minimum', E+'restricted_limit', E+'restricted_iff',
                    E+'restricted_profile', E+'minimizers', E+'integral_limit',
                    E+'strict_finite', E+'finite_floor', Q+'erdos170', Q+'value_slot',
                    SHORT+'value_error', SHORT+'value_iff', SHORT+'selected', E+'determination',
                    E+'checked_output', E+'effective_limit', Q+'rational_slot',
                    Q+'series_slot', Q+'witness_slot'}:
            require(not (points & PRIMITIVE),('serie antigua',name,sorted(points & PRIMITIVE)))
        if name.startswith(EVAL):
            forbidden = PRIMITIVE | MARKING | RIGIDITY | {PATH+'Cover.complete', E+'restricted_lower'}
            require(not (points & forbidden), ('evaluación',name,sorted(points & forbidden)))
        if name in ('Ruler170.Contact.Shape','Ruler170.Contact.cost','Ruler170.Contact.costs'):
            extra={n for n in points if n.startswith(('Ruler170.','Erdos170.','SparseRulers.'))
                   and not n.startswith('Ruler170.Contact.') and n!='Ruler170.phi'}
            require(not extra,('ecuación intrínseca',sorted(extra)[:8]))
        if name in ('Ruler170.Contact.minimum', 'Ruler170.Contact.unique',Q+'contact_slot'):
            needed={'Ruler170.Contact.attained',PATH+'Cover.complete'}
            if name=='Ruler170.Contact.unique':
                needed.update({'Ruler170.Contact.identifies',E+'restricted_equality'})
                require(not points & (MARKING | {E+'restricted_lower'}),('unicidad',name))
            else:
                needed.update({E+'restricted_lower','Ruler170.Contact.Shape.feasible'})
                require(not points & (RIGIDITY | {E+'restricted_equality'}),('mínimo',name))
            require(needed<=points,('ecuación',name,sorted(needed-points)))
            require(not PRIMITIVE & points,('serie antigua',name))
        if name in {'Ruler170.Contact.'+k for k in ('attained','family','many','from_profile',
                     'Shape.continuous','Shape.upper','Shape.feasible','injective')}:
            forbid = PRIMITIVE | MARKING | RIGIDITY | {PATH+'Cover.complete', E+'restricted_lower'}
            require(not (points & forbid), ('propiedad independiente',name,sorted(points & forbid)))
        if name==E+'restricted_value':
            require({E+'answer', 'Ruler170.value', E+'restricted_limit', 'Erdos170.erdos170'}
                    <=points, 'El puente con la fórmula anterior no usa los dos valores')
        if name in {E+'restricted_profile', E+'mirror_counterexample', E+'no_increase',
                    SHORT+'selected', SHORT+'value_error', SHORT+'value_iff'}:
            forbid = PRIMITIVE | MARKING | RIGIDITY | {PATH+'Cover.complete', E+'restricted_lower'}
            require(not (points & forbid),('selección',name,sorted(points & forbid)))
        if name in {E+'restricted_lower', E+'restricted_limit', Q+'erdos170', Q+'value_slot',
                    E+'lower_by_rigidity', E+'restricted_equality', E+'minimizers'}:
            required = {
                'Ruler170.Branches.Trees.RootArc.endpoint',
                PATH+'Cover.complete', PATH+'trunk',
                *(PATH+f'Section{j:02}.paidS{j:02}' for j in range(14)),
            }
            if name in {E+'lower_by_rigidity', E+'restricted_equality', E+'minimizers'}:
                required.update(RIGIDITY)
                forbidden = MARKING | {E+'restricted_lower', E+'marked_lower', E+'restricted_minimum'}
                if name==E+'lower_by_rigidity':
                    required.update({DRIFT+'complete_mass', E+'midpoint', E+'lower_of_rigidity'})
            else:
                required.update(MARKING | {
                    'Ruler170.FinitePoly.Tiny.tiny_rows',
                    'Ruler170.FinitePoly.moderate',
                    'Ruler170.Gram.Digits.Octets.Low.upper',
                    'Ruler170.Gram.Digits.Octets.High.upper',
                    E+'marked_lower', E+'restricted_lower', DRIFT+'complete_mass'})
                forbidden = RIGIDITY | {E+'lower_by_rigidity', E+'lower_of_rigidity'}
            require(not (points & forbidden), ('cruce de vías',name,sorted(points & forbidden)))
            if name in {Q+'erdos170', Q+'value_slot', E+'restricted_limit'}:
                required.update(('SparseRulers.feasible_to_rulers',
                    'SparseRulers.Reference.measure_of_ruler',
                    'SparseRulers.Reference.rulerConstant_eq_inf',
                    E+'restricted_profile', E+'restricted_constant', E+'restricted_minimum',
                    'SparseRulers.Reference.tendsto_ruler_minimum'))
            require(required<=points,('fuera de la ruta',sorted(required-points)))
            steps = {k for k in points if re.fullmatch(
                r'Ruler170\.Focus\.Lite\.Path\.(?:Main\d+|[SHQ]\d+P\d+)\.run', k)}
            leaves = {k for k in points if re.fullmatch(
                r'Ruler170\.Focus\.Lite\.Path\.[SHQ]\d+P\d+\.paid', k)}
            print('Paquetes',len(steps),'hojas',len(leaves))
            base = HERE.parents[1]/'project/Ruler170'
            made = {PATH+p.stem[len('FocusRun'):]+'.run' for p in base.glob('FocusRun*.lean')
                    if re.fullmatch(r'FocusRun(?:Main\d+|[SHQ]\d+P\d+)',p.stem)}
            require(steps==made, ('paquetes',sorted(steps^made)[:10]))
            require(len(leaves)==28,sorted(leaves))
            if detailed is None:
                import runpy
                detailed=runpy.run_path(str(HERE/'tree_inventory.py'))['summarize']('all',False)
            require(detailed<=points,('árbol incompleto',name,sorted(detailed-points)[:10]))
            require(not any(q.startswith(('Ruler170.Rapid.', 'Ruler170.Portable.'))
                            for q in points), 'La ruta principal depende del lector')
        if name==E+'determination':
            required = {E+k for k in ('restricted_lower','restricted_limit',
                'restricted_equality','finite_floor','strict_finite')}
            required.update(('Ruler170.Rapid.Codec.returned','Ruler170.Rapid.Control.Matches.accepts',
                             'Ruler170.Portable.Codec.equivalent','Ruler170.Rapid.amount_error',
                             CALC+'check_complete', CALC+'read_proposal', CALC+'proposal_matches',
                             CALC+'once_eq', CALC+'preparedWith_eq',
                             CALC+'calculate_error', CALC+'value_iff_error',
                             CALC+'trials_error', CALC+'trace_bound', CALC+'iterateQ_spec',
                             CALC+'adjoint_error', CALC+'primal_error', E+'effective_limit'))
            require(required<=points,sorted(required-points))
        if name==CALC+'guarded_complete':
            required={CALC+k for k in ('check_complete','fits_tape','unpad_tape','once_eq')}
            require(required<=points,sorted(required-points))
        if name==Q+'rational_slot':
            required={E+'effective_limit', CALC+'value_iff_error', E+'restricted_limit',
                      CALC+'accepted', CALC+'calculate_error', CALC+'approximation'}
            require(required<=points,sorted(required-points))
        if name==Q+'series_slot':
            required={SHORT+'expansion_certificate',E+'restricted_limit', Q+'erdos170'}
            require(required<=points,sorted(required-points))
        if name==Q+'witness_slot':
            required={CALC+'guarded_complete',CALC+'guarded_sound',E+'restricted_limit', Q+'erdos170'}
            require(required<=points,sorted(required-points))
    unused = set(labels)-total
    print('Unión',len(total),'exportadas adicionales',len(unused),sorted(unused)[:6])
    return terms

if __name__=='__main__':
    data,*targets = sys.argv[1:]
    require(targets,'Faltan conclusiones')
    report(HERE/data,targets)
