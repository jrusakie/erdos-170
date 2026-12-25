"""Fail-closed checks of named roots, closure, controls and log completeness."""
from array import array
from collections import Counter
import hashlib
from pathlib import Path
import re,sys
spec=Path(sys.argv[3]) if __name__=='__main__' and len(sys.argv)>3 else Path(__file__).resolve().parent
mods=(spec/'modules.txt').read_text(encoding="utf-8").splitlines()
roots=[tuple(r.split('\t')) for r in (spec/'roots.tsv').read_text(encoding="utf-8").splitlines()]
allowed={'propext','Quot.sound','Classical.choice'}
main='Erdos170.erdos170'
def require(ok,what):
    if not ok: raise ValueError(what)
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for record in iter(lambda:f.read(1<<20),b''): h.update(record)
    return h.hexdigest()
def validate(log,rc):
    require(rc==0 and log.strip(),'missing/nonzero replay result')
    data=log.splitlines()
    require(len(roots)==len(set(n for k,n in roots)) and len(mods)==len(set(mods)),
            'duplicate specifications')
    required=[main,main+'.answer',main+'.effective','Erdos170.minimum_eq',
              'SparseRulers.feasible_to_rulers','SparseRulers.PolynomialFormula.ruler_minimum_exact',
              'Ruler170.Unrestricted.exclusion',main+'.existing_bounds',main+'.explicit']
    require(set(required)<=set(n for k,n in roots),'missing required root')
    def fields(tag):
        return [s.split()[1:] for s in data if s.startswith(tag+' ')]
    for tag in ('ROOT','REPLAYED'):
        require(fields(tag)==[list(t) for t in roots],tag+' count/order/name mismatch')
    ml=fields('MODULE')
    require([n for n,_ in ml]==mods,'module mismatch')
    ex=fields('EXCLUDED')
    require(sorted(r[0] for r in ex)==sorted('Ruler170.Packed.'+n+'._unsafe_rec'
             for n in ('rev','ok','pairOK')), 'unexpected generated exclusions')
    nlocal=sum(int(v) for n,v in ml)
    require(nlocal>=len(roots) and fields('INVENTORY')==[[str(x) for x in
        (len(mods),nlocal,len(roots),len(ex))]],'local inventory')
    g=fields('GRAPH')
    require(len(g)==1 and set(' '.join(g[0][2:]).strip('[]').split(', '))==allowed,
            'unexpected graph or postulates')
    nc,ne=map(int,g[0][:2])
    require(nc>=nlocal and ne>0,'empty graph')
    require(fields('REGENERATED')==[[str(nc),'TRUST','0','IMPORTS','0']],'kernel counts')
    require(fields('POSITIVE')==[['theorem']] and fields('REJECTED')==
            [['type','declTypeMismatch'],['proof','declTypeMismatch']],'missing rejections')
    require(data[-1]==f'AUDIT PASS {len(roots)} {nlocal} {nc}', 'missing final marker')
    require(all(line and line.split()[0] in
          {'MODULE','EXCLUDED','ROOT','INVENTORY','VISITED','GRAPH','REGENERATED','REPLAYED',
           'POSITIVE','REJECTED','AUDIT'} for line in data),'stray diagnostics in replay log')
    require(data.count(data[-1])==1,'repeated final marker')
    return nlocal,nc,ne

def analyze(directory,rc):
    log=(directory/'replay.log').read_text(encoding="utf-8")
    nlocal,nc,ne=validate(log,rc)
    for trial,bad,code in [('empty','',0),('exit',log,1),
          ('missing',log.replace('REPLAYED thm '+main+'\n',''),0),
          ('spurious',log+'PANIC\n',0),
          ('postulate',log.replace('propext','otherAx'),0)]:
        try: validate(bad,code)
        except ValueError: print('LOG rejected',trial)
        else: raise ValueError('control not rejected '+trial)
    records=[l.split('\t') for l in (directory/'nodes.tsv').read_text(encoding='utf-8').splitlines()]
    names={n:i for i,(n,m,k) in enumerate(records)}
    local=(directory/'local.txt').read_text(encoding='utf-8').splitlines()
    require(len(names)==len(records)==nc and len(set(local))==len(local)==nlocal,'node count')
    require(set(local)=={n for n,m,k in records if m in mods},'local nodes mismatch')
    require({n for n,m,k in records if k=='postulate'}==allowed,'axioms mismatch')
    for k,n in roots: require(records[names[n]][2]==k and n in local,'bad root '+n)
    print('GRAPH',nc,ne,'LOCAL',nlocal,'ROOTS',len(roots))
    print('KINDS',dict(sorted(Counter(k for n,m,k in records).items())))
    adj=[array('I') for _ in records]
    pred=[array('I') for _ in records]
    num=0
    with (directory/'edges.tsv').open(encoding='utf-8') as f:
        for line in f:
            a,r,b=line.rstrip('\n').split('\t')
            i,j=names[a],names[b]
            adj[i].append(j)
            pred[j].append(i)
            num+=1
    require(num==ne,'wrong number of references')
    def reach(graph,start):
        todo=list(start)
        seen=set()
        while todo:
            i=todo.pop()
            if i not in seen:
                seen.add(i)
                todo.extend(graph[i])
        return seen
    def from_names(ns): return reach(adj,(names[n] for n in ns))
    require(len(from_names(local))==nc,'disconnected graph')
    ax={n:reach(pred,[names[n]]) for n in allowed}
    def axioms(n): return ','.join(sorted(a for a,s in ax.items() if names[n] in s)) or '-'
    with (directory/'axioms.tsv').open('w',encoding='utf-8') as f:
        for n in sorted(local): f.write(n+'\t'+axioms(n)+'\n')
    with (directory/'roots-axioms.tsv').open('w',encoding='utf-8') as f:
        for k,n in roots: f.write(n+'\t'+k+'\t'+axioms(n)+'\n')
    def require_edges(n,want,exclude):
        group=from_names([n])
        ids={records[i][0] for i in group}
        for target in want: require(target in ids,n+' lacks '+target)
        for t in ids: require(not t.startswith(exclude),n+' reaches forbidden '+t)
        print('CLOSURE',n,len(ids),'LOCAL',len(set(local)&ids),'AXIOMS',axioms(n))
        return ids
    forbidden=('SparseRulers.','Erdos170.F','Erdos170.Target',
        'Ruler170.Example.', 'Ruler170.Unrestricted.')
    require_edges('Ruler170.numerator',['Ruler170.count','Ruler170.statistic','Ruler170.lag'],
                  forbidden+('Ruler170.value',))
    require_edges(main+'.answer',['Ruler170.value','Ruler170.digit','Ruler170.numerator'],forbidden)
    require_edges('Ruler170.Arithmetic.delta',['Ruler170.Arithmetic.bit','Ruler170.lag',
          'Ruler170.Arithmetic.tally','Ruler170.Arithmetic.u'],
          forbidden+('Ruler170.count','Ruler170.cut','Ruler170.statistic','Ruler170.value',
                     'Ruler170.numerator','Ruler170.digit','Real.sqrt'))
    require_edges(main+'.explicit',[main,'Ruler170.Beginning.initial',
          'Ruler170.Arithmetic.certified','Ruler170.Arithmetic.formula','Ruler170.Arithmetic.tally_eq'],
          ('Ruler170.Example.', 'Ruler170.Packed.', 'SparseRulers.PolynomialFormula.'))
    require_edges('SparseRulers.PolynomialFormula.coefficient',[],
        ('SparseRulers.Reference.F','SparseRulers.Reference.rulerConstant','Erdos170.'))
    require_edges(main,['Erdos170.minimum_eq',main+'.answer',
        'SparseRulers.Reference.tendsto_ruler_minimum','SparseRulers.feasible_to_rulers',
        'SparseRulers.IntegerSeries.coefficient_bounds'],
        ('Ruler170.Example.','Ruler170.Packed.','SparseRulers.PolynomialFormula.'))
    require_edges(main+'.polynomial_limit',['SparseRulers.PolynomialFormula.ruler_minimum_exact',
        'Erdos170.minimum_eq'],('Ruler170.Example.','Ruler170.Packed.'))
    require_edges('Ruler170.Unrestricted.exclusion',['Ruler170.Example.valid',
        'Ruler170.Refinement.profile_bound','SparseRulers.feasible_to_rulers'],
        ('SparseRulers.PolynomialFormula.',))
    if 'Ruler170.Rate' in mods:
        require_edges(main+'.modulus',['Ruler170.Rate.modulus','Ruler170.Rate.seed_exists',
           'SparseRulers.CyclicBasis.good_block','SparseRulers.CyclicBasis.periods_from_block',
           'SparseRulers.Reference.product_from_block','Erdos170.F',main+'.effective'],
           ('Ruler170.Example.', 'Ruler170.Packed.', 'SparseRulers.PolynomialFormula.'))
    if 'Ruler170.Attainment' in mods:
        require_edges(main+'.minimum',['Ruler170.Compactness.attained',
          'Ruler170.Compactness.dominates','Ruler170.Compactness.tendsto_corr',
          'SparseRulers.Reference.rulerConstant_le_mass'],
          ('Ruler170.Example.', 'Ruler170.Packed.', 'SparseRulers.PolynomialFormula.'))
    if 'Capacity' in mods:
        sr='SparseRuler.'
        require_edges(sr+'dual_limit',[sr+'capacity_grows',sr+'saturation',sr+'step',
            main+'.squared_limit',main],('Ruler170.Example.', 'Ruler170.Packed.',sr+'wichmann'))
        require_edges(sr+'not_wichmann_conjecture',[sr+t for t in ('WichmannStatement',
            'IsOptimal','IsMinimal','IsMaximal','complete_iff','encode','cofinal','realize',
            'saturation','maximal_iff','eventual_exclusion','family_cost')]
            +[main+'.eventual','Ruler170.Example.valid'],('Profiles.',sr+'dual_limit'))
    if 'Profiles.All' in mods:
        branch=('Erdos170.erdos170','Ruler170.value','SparseRulers.Reference.rulerConstant',
            'SparseRulers.feasible_to_rulers','SparseRulers.Reference.tendsto_ruler_minimum')
        profile='SparseRulers.Profiles.'
        require_edges('Erdos170.profiles',[profile+s for s in ('all_spans','realize',
            'finite_observation','zoom_converges','eventually_zoom','moved','necessary','covered_set')]
            +['SparseRulers.Projection.tracked_matchings','SparseRulers.MatchingSample.weighted_sample',
              'SparseRulers.Cylinder.tracked_vector','SparseRulers.Cylinder.repair_track'],
              branch+('Ruler170.Example.', 'Erdos170.F'))
        require_edges('Erdos170.via_profiles',['Erdos170.profiles','Erdos170.minimum_eq',
              'SparseRulers.Reference.measure_of_ruler','Erdos170.F'],branch+('Ruler170.Example.',))
        require_edges('Erdos170.optimal_shapes',['Erdos170.profiles',main],())
        if 'Profiles.DirectFormula' in mods:
            fd='Ruler170.FiniteBound.'
            old={'SparseRulers.Reference.rulerConstant','SparseRulers.feasible_to_rulers',
                'SparseRulers.Reference.tendsto_ruler_minimum','SparseRulers.Reference.eventually_product',
                'SparseRulers.IntegerSeries.scan_measure','SparseRulers.IntegerSeries.coefficient_bounds',
                'Ruler170.Arithmetic.tally_eq','Ruler170.cut_bounds','Ruler170.digit_range',
                'Ruler170.value_eq','Ruler170.rounded','Ruler170.Beginning.initial'}
            for n in [fd+'direct','Erdos170.finite_floor']:
                require_edges(n,[fd+x for x in ('snapped','layers','budget','integer_round','distribute')]
                    +['Ruler170.count','Ruler170.lag'],branch+('MeasureTheory.', 'Real.sqrt',
                        'SparseRulers.IntegerSeries.', 'SparseRulers.Profiles.','Ruler170.Packed.'))
            require_edges(fd+'tally_identity',[fd+'positive','Ruler170.Arithmetic.gate_eq'],
                forbidden+('Real.sqrt','MeasureTheory.', 'Ruler170.value'))
            exact_parts=['Erdos170.limit_floor','Erdos170.finite_floor','Erdos170.via_profiles',
                'Erdos170.profiles','Ruler170.Arithmetic.delta','SparseRulers.Histogram.grid_measure']
            exact_parts.extend(fd+n for n in
                ('grid_upper','grid_lower','direct','tally_identity','start','sum_digits'))
            ids=require_edges('Erdos170.direct_formula',exact_parts,
                branch+tuple(old)+('SparseRulers.PolynomialFormula.', 'Ruler170.Example.', 'Ruler170.Packed.'))
            require(not any('rounded_floor' in n for n in ids),'reused measure rounding')
            alt=require_edges('Erdos170.alternative',exact_parts+['Erdos170.direct_formula',
                main+'.answer','Ruler170.value'],tuple(old)+('Ruler170.Example.', 'Ruler170.Packed.'))
            require(main not in alt and all(not n.startswith(main+'.') or n==main+'.answer' or
                n.startswith(main+'.answer.') for n in alt),
                'the alternate proof reaches the original theorem')
        ex='Ruler170.Example.'
        require_edges(ex+'counterexample',['Erdos170.profiles',ex+'obstruction',ex+'admissible',
            ex+'angle_margin',ex+'excess',ex+'pushed_gap','Ruler170.Pairs.in_gap',
            'Ruler170.Pairs.diagonal',profile+'two_rows'],branch+(ex+'no_split',))
        require_edges(ex+'no_split',[ex+'no_three_modes',ex+'exact_at',ex+'angle_window',
            ex+'mode_lip',ex+'Rotation.rot_id',ex+'Rotation.row1',ex+'Rotation.row2',
            ex+'Rotation.row3'],branch+(ex+'obstruction',ex+'admissible'))
        if 'Profiles.Phases' in mods:
            require_edges(ex+'no_principal',[ex+n for n in ('no_phases','necessary_phases',
                'possible','powerAt','barriers','first_small','sine_small','sine_lip','sine_at',
                'Rotation.rowSin','Rotation.rotS_id','Rotation.certified_sine','Rotation.row1',
                'Rotation.row2','Rotation.row3')],branch+(ex+'obstruction',ex+'admissible',
                ex+'no_split',ex+'no_three_modes'))
    selected=from_names(n for k,n in roots)
    print('SELECTED',len(selected))
    with (directory/'selected.txt').open('w',encoding='utf-8') as f:
        for n in sorted(records[i][0] for i in selected): f.write(n+'\n')
    for name in ['nodes.tsv','edges.tsv','local.txt','axioms.tsv','roots-axioms.tsv','selected.txt']:
        print('SHA256',name,digest(directory/name))
    print('GRAPH PASS')
if __name__=='__main__':
    analyze(Path(sys.argv[1]),int(sys.argv[2]))
