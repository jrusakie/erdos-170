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
    required=['Erdos170.erdos170', 'Erdos170.erdos170.answer', 'Erdos170.mem_exact', 'Erdos170.erdos170.explicit', 'Erdos170.erdos170.existing_bounds', 'Erdos170.erdos170.rationals', 'Erdos170.erdos170.effective', 'Short170.convergence', 'Short170.rational_infimum', 'Short170.prime_scale', 'AutocorrRulers.Tower.erdos_170_autocorrelation_bound', 'Erdos170.finite_floor']
    require(set(required)<=set(n for k,n in roots),'missing required root')
    def fields(tag):
        return [s.split()[1:] for s in data if s.startswith(tag+' ')]
    for tag in ('ROOT','REPLAYED'):
        require(fields(tag)==[list(t) for t in roots],tag+' count/order/name mismatch')
    ml=fields('MODULE')
    require([n for n,_ in ml]==mods,'module mismatch')
    ex=fields('EXCLUDED')
    require(not ex or ex==[['AutocorrRulers.FoldingAndPatching.runCarry._unsafe_rec']],
            'unknown compiler exclusions')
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
    old=('SparseRulers.','Profiles.','Ruler170.Example.', 'Ruler170.Packed.',
         'Ruler170.Unrestricted.', 'Ruler170.Refinement.')
    require(not any(n.startswith(old) for n in names),'other proof branch present')
    clean=old+('Erdos170.F','Erdos170.Perfect','AutocorrRulers.', 'Short170.')
    require_edges('Ruler170.numerator',['Ruler170.count','Ruler170.statistic','Ruler170.lag'],
        clean+('Ruler170.value',))
    require_edges(main+'.answer',['Ruler170.value','Ruler170.digit','Ruler170.numerator'],clean)
    require_edges('Ruler170.Arithmetic.delta',['Ruler170.Arithmetic.bit','Ruler170.lag',
          'Ruler170.Arithmetic.tally','Ruler170.Arithmetic.u'],
          clean+('Ruler170.count','Ruler170.cut','Ruler170.statistic','Ruler170.value',
                     'Ruler170.numerator','Ruler170.digit','Real.sqrt'))
    tower='AutocorrRulers.Tower.'
    ar='AutocorrRulers.'
    s='Short170.'
    u='Ruler170.FiniteBound.'
    require_edges('Erdos170.finite_floor',[u+n for n in ('snapped','layers','budget',
        'integer_round','distribute')]+['Erdos170.mem_exact','Ruler170.count'],
        (main,tower,s+'C',s+'convergence',s+'upper_profile',s+'prime_scale','Ruler170.value'))
    require_edges(s+'convergence',[s+n for n in ('prime_scale','seed','top_band',
        'choose_column','all_spans')]+['Nat.eventually_exists_prime_mem_Ioc',
        ar+'CarryFolding.exists_ruzsa_cyclic_basis','Erdos170.F'],(main,tower,'Ruler170.'))
    require_edges(s+'rational_infimum',[s+n for n in ('price','rational','effective_offer',
        'lag_score','strict','below','upper_profile')]+[tower+'erdos_170_autocorrelation_bound'],
        (main,'Ruler170.value'))
    require_edges(main,[s+n for n in ('convergence','upper_profile','cut_bounds','price',
        'strict','below','above')]+[tower+'erdos_170_autocorrelation_bound',
        tower+'steady_state_tower',ar+'SplitStep.ruzsa_split_step',ar+'Patching.patch_exceptional_distances',
        ar+'HyperplaneCover.simultaneous_hyperplane_cover','Erdos170.finite_floor',
        'Erdos170.mem_exact',main+'.answer','Ruler170.series'],('Ruler170.Leech.',))
    require_edges(main+'.explicit',[main,'Ruler170.start','Ruler170.Leech.lower',
          'Ruler170.Arithmetic.certified','Ruler170.Arithmetic.formula','Ruler170.Arithmetic.tally_eq'],old)
    selected=from_names(n for k,n in roots)
    print('SELECTED',len(selected))
    with (directory/'selected.txt').open('w',encoding='utf-8') as f:
        for n in sorted(records[i][0] for i in selected): f.write(n+'\n')
    for name in ['nodes.tsv','edges.tsv','local.txt','axioms.tsv','roots-axioms.tsv','selected.txt']:
        print('SHA256',name,digest(directory/name))
    print('GRAPH PASS')
if __name__=='__main__':
    analyze(Path(sys.argv[1]),int(sys.argv[2]))
