"""Owner, selected body and duplicated names under Lean 4.36 import semantics."""
from external import *
CANARIES={'CategoryTheory.Abelian.instIsStableUnderBaseChangeEpimorphisms',
'CategoryTheory.Abelian.instIsStableUnderCobaseChangeMonomorphisms',
'List.flatMapM.loop.eq_def','String.Slice.Pattern.Model.split._unary.induct_unfolding',
'String.Slice.Pos.skipWhile._unary.induct_unfolding','String.Slice.Pos.revSkipWhile._unary.induct_unfolding'}
GOLD={'Ruler170.phi.eq_1','Ruler170.numerator.eq_1','Ruler170.digit.eq_1'}
def graph_check(gh):
    inventory=BASE/('inventory-'+gh+'.json')
    g=get(inventory)
    same(g['build'],sha(E/'built.json'),'build identity')
    same(g['plan'],sha(E/'plan.json'),'plan')
    same(g['receipt'],sha(log('external/graph-'+gh,'json')),'graph receipt')
    same(g['roots'],ROOTS,'targets')
    f=tree(gh)/'nodes.tsv'
    same(g['files']['nodes.tsv'],sha(f),'graph nodes')
    used={}
    with f.open() as inp:
        for line in inp:
            n,m,k=line.rstrip('\n').split('\t')
            need(n not in used,('duplicate merged name',n))
            used[n]=unquote(m)
    same(len(used),g['count'],'nodes')
    return used,sha(inventory)
def launch(token,src):
    f=B/'companion'/(src+'.lean')
    scripts={'MergedAudit':'d42852e33d42f6975947ed48f6fdd25dfe991fc3d0ad3d044a1d3076b88ca5a5'}
    same(sha(f),scripts[src],'merge control')
    tag='external/merged-'+token
    r=checked(tag,[BIN/'lean','-j1','-DElab.async=false','--run',f],seconds=1200,rss=19*G,period=1)
    clean_text(readlog(tag),'merge')
    put(BASE/('merged-'+token+'.binding.json'),dict(when=utc(),receipt=sha(log(tag,'json')),
        build=sha(E/'built.json'),program=str(f),source=sha(f),driver=sha(__file__)))
def inspect(token,gh,out):
    tag='external/merged-'+token
    bindings=get(log(tag+'.binding','json'))
    same(bindings['build'],sha(E/'built.json'),'build')
    same(bindings['source'],sha(bindings['program']),'inspector')
    same(bindings['receipt'],sha(log(tag,'json')),'merge receipt')
    receipt=verify_receipt(tag)
    same(receipt['argv'][5:],[str(BIN/'lean'),'-j1','-DElab.async=false','--run',bindings['program']],'run')
    same(receipt['environment'],env(PATHS),'paths')
    used,inv=graph_check(gh)
    data=readlog(tag);clean_text(data,'import')
    lines=data.strip().splitlines()
    result=re.fullmatch(r'MERGE PASS (\d+) (\d+) (\d+) (\d+) (\d+)',lines[-1])
    need(result,'incomplete merge audit')
    modules={};numbers={};adj=defaultdict(set);copies=defaultdict(list);axs=[]
    for line in lines[:-1]:
        k,*a=line.split('\t')
        if k=='MOD':
            i,n,p,ct,skip,ax=a
            i=int(i);n=unquote(n)
            need(n not in numbers and i==len(modules),('index',i,n))
            path=Path(p)
            need(path.is_file() and path.resolve()==path,('resolution',p))
            suff=rel(n.replace('«','').replace('»','')).with_suffix('.olean')
            if n in PLAN['sources']:
                same(path,OUT/suff,'proof path')
            else:
                need(path in (V/suff,T/'lib/lean'/suff),('external path',n,p))
            modules[i]=(n,int(ct),int(skip),int(ax),p)
            numbers[n]=i
        elif k=='IMPORT':
            i,n=a;adj[int(i)].add(unquote(n))
        elif k=='AX':axs.append(a)
        elif k=='COPY':
            n,owner,j,ty,sel,sig,group,body=a
            copies[n].append((int(owner),int(j),ty,sel,sig,group,body))
        else:raise ValueError(('unknown merge record',k))
    all_count=sum(m[1] for m in modules.values())
    instances=sum(map(len,copies.values()))
    total=all_count-instances+len(copies)
    same(list(map(int,result.groups())),[len(modules),all_count,total,len(copies),instances],'merge count')
    subset=set(PLAN['order']);need(subset<=numbers.keys(),'absent proof module')
    need(set(used.values())<=numbers.keys(),'missing owner')
    ancestors=[];byname={};core=[];suspects=[]
    for i,(n,ct,skip,ax,p) in modules.items():
        prev=0
        for other in adj[i]:
            j=numbers[other]
            need(j<i,('non-topological module order',n,other))
            prev|=ancestors[j]
        ancestors.append(prev|(1<<i))
        if n in subset:
            same(subset&adj[i],set(PLAN['sources'][n]['own']),('proof edges',n))
            byname[n]=dict(count=ct,excluded_by_replay_flags=skip,axioms=ax)
            if PLAN['sources'][n]['kind'] in ('sharp','arithmetic','transfer'):
                core.append(n)
                if ax:suspects.append((n,ax))
    full=ancestors[numbers[ROOT]]
    same(full.bit_count(),len(modules),'unrelated module')
    mine=sum(1<<numbers[x] for x in subset)
    extra=full^mine
    scopes={n:dict(all=ancestors[numbers[n]].bit_count(),own=(ancestors[numbers[n]]&mine).bit_count(),
        extra_missing=(extra&~ancestors[numbers[n]]).bit_count()) for n in sorted(EXPECTED_ROOTS)}
    records={};differ=set();in_graph=set();skips=[];ownskips=[]
    for n,cases in copies.items():
        first=cases[0][1];last=cases[-1][1];seen=0;rows=[]
        if n in used:in_graph.add(n)
        for owner,j,ty,sel,sig,group,body in cases:
            need(owner==first and ty==sel=='thm' and sig==group=='true',('non-canonical duplicates',n,cases))
            need(body in ('true','false'),body)
            if body=='false':differ.add(n)
            skipped=bool(seen & ancestors[j])
            name=modules[j][0]
            if skipped:
                skips.append([name,n])
                if name in subset:ownskips.append([name,n])
            seen|=1<<j
            rows.append(dict(module=name,same_body=body=='true',imports_prior_copy=skipped))
        need(cases[-1][-1]=='true',('last body mismatch',n))
        if n in used:same(used[n],modules[first][0],'owner in graph')
        records[n]=dict(first=modules[first][0],last=modules[last][0],copies=rows,in_graph=n in used)
    summary=dict(utc=utc(),graph=inv,nodes=sha(tree(gh)/'nodes.tsv'),source=bindings['source'],build=bindings['build'],
      driver=sha(__file__),receipt=bindings['receipt'],scopes=scopes,modules=len(modules),constants=total,
      occurrences=all_count,repeated=len(records),instances=instances,record=records,used=sorted(in_graph),
      different=sorted(differ),different_used=sorted(in_graph&differ),duplicate_roots=sorted(set(ROOTS)&in_graph),
      expert_candidates_missing=sorted(CANARIES-differ),potentially_skipped=skips,plan_skipped=ownskips,
      counts=byname,own_axiom_modules=suspects,own_axiom_names=axs,
      own_count=sum(byname[x]['count'] for x in core),own_unsafe_or_partial=sum(byname[x]['excluded_by_replay_flags'] for x in core))
    put(BASE/('merged-summary-'+out+'.json'),summary)
    print('MERGE COUNTS',len(modules),total,len(copies),len(in_graph),len(differ),len(differ&in_graph),len(ownskips))
    print('IMPORTS',scopes)
    need(GOLD<=in_graph and not GOLD&differ,('missing expected equations',GOLD-in_graph,GOLD&differ))
    need(CANARIES<=differ,('expected external differences not found',CANARIES-differ))
    need(not summary['duplicate_roots'] and not suspects and not (differ&in_graph),
        ('manual review required',summary['duplicate_roots'],suspects,summary['different_used']))
    print('MERGED ROOTS PASS',len(ROOTS),flush=True)
if __name__=='__main__':
    lock=batchlock()
    prerequisite()
    mode,*args=sys.argv[1:]
    if mode=='launch':launch(*args)
    elif mode=='inspect':inspect(*args)
    else:raise ValueError(mode)
