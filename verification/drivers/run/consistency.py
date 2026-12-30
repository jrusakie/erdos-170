"""Final local consistency check for the evidence of this build, not a proof verifier.
Reads only the locked inputs, new build and its own control records. Failed attempts
remain on disk. A partial set of receipts never produces the final file.
"""
from official_fresh import *
import external as ext
import validate
import witness
from pathlib import Path
MANDATORY=['headers','routeheads','axioms','original','slot','types','weights','extra','arithmetic',
           'typesbad','weightsbad','extrabad','Equality','RejectedEquality']
FIXTURES=['receipts','original','removed','weaker','openHole','extraAxiom','Width.lean','MissingBlock.lean',
          'compile','ordinary','fresh']
CROSS=['graph','missing','substitution','export','pair','index','alter','cross']
def timing(tag,code=0):
    r=verify_receipt(tag,code)
    mem=re.findall(r'(\d+)\s+peak memory footprint',log(tag,'err').read_text())
    need(len(mem)==1 and int(mem[0])>0,('memory accounting',tag))
    return dict(tag=tag,end=r['end']['utc'],start=r['start']['utc'],wall=r['elapsed'],rss=r['peak'],
                footprint=int(mem[0]),exit=code,sha=sha(log(tag,'json')))
def one(folder,pattern,expected):
    files=[f for f in folder.glob(pattern) if all(get(f).get(k)==v for k,v in expected.items())]
    need(len(files)==1,('expect unique successful record',pattern,files))
    return files[0]
def review_code(r):
    same(r['supervisor'],sha(B/'guard.py'),'monitor')
    for key in ('common','verification'):
        candidates=[*B.glob('*.py'),*E.glob('*-before-*.py')]
        need(any(sha(p)==r[key] for p in candidates),('missing checker version',r['tag'],key))
    for k,d in r.get('additions',{}).items():
        same(sha(B/'companion'/k),d,('diagnostic input',k))
def check_gates(ledger,build):
    ok={};numbers={};paths={}
    g=E/'gates'
    verifies=sorted((get(f) for f in g.glob('*-verify.pass.json') if get(f)['ledger']==ledger),key=lambda d:d['when'])
    need(len(verifies)>=2,'repeat final integrity control')
    checks=[]
    for r in [verifies[0],verifies[-1]]:
        review_code(r)
        audit=E/(r['tag'].split('/')[-1].removesuffix('-verify')+'-verified.json')
        same(sha(audit),r['receipt'],'tally')
        a=get(audit)
        need(a['work']==ledger and a['vendor_checked'] and a['sources']==2744 and
             a['sources_digest']==PLAN['sha256'],'full project lock')
        checks.append(a)
    for k in ('sources','outputs','groups','work','combined_objects','bytes','warnings','printed','starts','disk_ledger','charged'):
        same(checks[0][k],checks[1][k],'end comparison '+k)
    for step in MANDATORY+['SecantAudit','StreamAudit']:
        found=list(g.glob('*-'+step+'.pass.json'))
        if step in ('SecantAudit','StreamAudit') and not found:continue
        f=one(g,'*-'+step+'.pass.json',{'ledger':ledger,'which':step})
        r=get(f);review_code(r);tag=r['tag'];paths[step]=f
        same(r['proof'],sha(E/'plan.json'),'plan')
        same(r['receipt'],sha(log(tag,'json')),'gate receipt')
        if step not in ('Equality','RejectedEquality','SecantAudit','StreamAudit'):
            same(r['inputs'],sha(E/'check-sources.json'),'input controls')
        else:
            src=B/'companion'/verify_receipt(tag,int(step=='RejectedEquality'))['argv'][-1]
            same(r['inputs'],sha(src),'companion')
        code=int(step.endswith('bad') or step=='RejectedEquality')
        ok[step]=dict(control=sha(f),**timing(tag,code))
    cmp=get(log(get(paths['original'])['tag']+'.comparison','json'))
    same(cmp['source'],PLAN['statement'],'statement')
    for f,h in cmp['objects'].items():same(sha(C/'work/sharp/route/statement/FormalConjectures/ErdosProblems'/f),h,f)
    spans=get(log(get(paths['headers'])['tag']+'.span','json'))['closures']
    same(set(spans[ROOT]),set(PLAN['order']),'maximal root')
    for n,r in spans.items():numbers[n]=len(r)
    axfile=log(get(paths['axioms'])['tag']+'.roots','json')
    same(set(get(axfile)),set(ROOTS),'axiom names')
    same(dict(printed_axioms(readlog(get(paths['axioms'])['tag']))),get(axfile),'printed axioms')
    for n,actual in get(axfile).items():need(set(actual)<=STANDARD,('nonstandard',n))
    res=dict(checks=ok,spans=numbers,root_axioms=sha(axfile),statement=cmp,
             first=verifies[0]['when'],last=verifies[-1]['when'],build_tally=checks[-1])
    fixtures={}
    for step in FIXTURES:
        f=one(E,'neg-*-'+step+'.json',{'build':build,'test':step})
        r=get(f)
        same(r['fixture'],sha(B/'negative/fixtures.json'),'negative witnesses')
        tok=f.name.removeprefix('neg-').removesuffix('-'+step+'.json')
        sub=[]
        if step in ('compile','ordinary','fresh'):
            for n in ('Sound','Planted'):
                sub.append(timing('negative/'+tok+'-'+n+'-'+step,int(n=='Planted' and step!='compile')))
        elif step!='receipts':
            sub.append(timing('negative/'+tok+'-'+step,int(step in ('removed','weaker','Width.lean','MissingBlock.lean'))))
        fixtures[step]=dict(pass_sha=sha(f),checks=sub)
    for p,h in get(B/'negative/fixtures.json').items():same(h,sha(B/'negative'/p),p)
    same((B/'negative/MissingBlock-public.lean').read_bytes(),b'module\n'+(B/'negative/MissingBlock.lean').read_bytes(),'public import diagnostic')
    res['negative']=fixtures
    return res
def official_coverage(first,last,ax):
    om=ordered_modules()
    split=get(E/'order-451.json')
    same(split['order'],list(om),'order')
    same(split['driver'],sha(B/'official_grouped.py'),'grouped driver')
    ordinary=received(False);fresh=received(True)
    same(list(ordinary),list(om),'complete ordinary')
    same(Counter(k for v in ordinary.values() for k in v['replayed']),Counter(PLAN['order']),'ordinary scope')
    o=get(E/'ordinary-pass.json')
    same(o['ledger'],sha(E/'ordinary.ndjson'),'complete ledger')
    same(o['selection'],confirm_resolution(True),'same single-module selector')
    need(o['invocations']==o['modules']==2744 and all(x['replayed']==[k] for k,x in ordinary.items()),'explicit singletons')
    endchk=get(E/'resolution-end.json')
    same(endchk['script'],sha(B/'recheck_resolution.py'),'end control')
    same(endchk['initial'],o['selection'],'resolution reference')
    before=get(E/'resolution-pass.json')['trials']
    same(set(before),set(endchk['records']),'name scope repeated')
    for n,z in endchk['records'].items():
        earlier=verify_receipt(before[n]['tag'])
        new=verify_receipt(z['tag'])
        same(z['sha'],sha(log(z['tag'],'json')),'last resolution receipt')
        for k in ('argv','cwd','environment','stdout_sha','supervisor','exit','stop'):same(new[k],earlier[k],(n,k))
        need(o['utc']<=new['start']['utc']<=new['end']['utc']<last,'resolution replay outside scope')
    need(ROOT in fresh,'missing official fresh replay of largest root')
    prev=max(first,ax);tot=0
    for is_new,cases in [(False,ordinary),(True,fresh)]:
        for n,r in cases.items():
            raw=get(log(r['tag'],'json'))
            need(prev<=raw['start']['utc']<=r['end']<last,('order',n))
            prev=r['end']
            same(raw['end']['utc'],prev,'receipt end')
            same(raw['elapsed'],r['elapsed'],'wall')
            same(raw['peak'],r['peak'],'RSS')
            tot+=raw['elapsed']
    return dict(ordinary=o,fresh=fresh,fresh_driver=sha(B/'official_fresh.py'),ledger=sha(E/'fresh.ndjson'),seconds=tot,
                checker=sha(BIN/'leanchecker'),ordinary_initial=sha(B/'official.py'),ordinary_single=sha(B/'official_single.py'),ordinary_driver=sha(B/'official_grouped.py'),resolution=o['selection'],after_selection=sha(E/'resolution-end.json'))
def cross_checks(build,ax,wtag):
    b=ext.BASE
    runs={};info={}
    for action in CROSS:
        f=one(b,'pass-'+action+'-*.json',{'build':build,'action':action})
        c=get(f);info[action]=c
        kind={'cross':'cross-intact','alter':'cross-alter'}.get(action,action)
        tag='external/'+kind+'-'+c['token']
        bad=action in ('missing','substitution','alter')
        runs[action]=dict(driver=c['code'],record=sha(f),**timing(tag,int(bad)))
    ex=info['export']['token'];gh=info['graph']['token'];idx=info['index']['token']
    f,data,link=ext.aligned(ex)
    same(link['axioms'],ax,'printed-vs-exported')
    same(link['graph'],gh,'same graph')
    same(link['pair'],info['pair']['token'],'same pairing')
    same(info['index']['params'],[ex],'same export')
    for action in ('alter','cross'):same(info[action]['params'],[idx],'same index')
    index=ext.indexdir(idx); x=get(index/'index.json')
    same(x['hash'],data['hash'],'index identity')
    for k,h in x['files'].items():same(sha(index/(k+'.bin')),h,'binary index '+k)
    same(x['mutation'][2],sha(index/'mutated.bin'),'numeric probe')
    c=readlog(runs['cross']['tag']).strip().splitlines()[-1]
    m=re.fullmatch(r'CROSS PASS (\d+) (\d+) (\d+)',c)
    need(m and int(m[1])==data['declarations'] and int(m[2])==data['expressions'] and int(m[3])>0,c)
    body=b/('body-paths-'+wtag+'.json')
    w=get(body)
    need(w['body_only'] and not w['issues'] and w['packets']==594 and w['proof']==build,'body controls')
    same(w['graph'],sha(b/('aligned-'+ex+'.json')),'witnesses')
    same(w['stream'],data['hash'],'witness bytes')
    same(w['program'],sha(B/'witness.py'),'paths program')
    same(w['immediate'],witness.IMMEDIATE,'body requirements')
    for n,ds in witness.WALKS.items():
        for d in ds:need(w['walks'][n][d][0]==n and w['walks'][n][d][-1]==d,(n,d))
    audit=one(b,'merged-summary-*.json',{'build':build,'graph':sha(b/('inventory-'+gh+'.json'))})
    merge=get(audit)
    same(merge['nodes'],data['tables']['nodes.tsv'],'duplicate census graph')
    same(merge['scopes'][ROOT]['own'],len(PLAN['order']),'actual import coverage')
    need(not merge['different_used'] and not merge['duplicate_roots'] and not merge['own_axiom_modules'],
         'pending duplicate or axiom audit')
    meta=one(b,'merged-*.binding.json',{'build':build,'receipt':merge['receipt']})
    stem='external/'+meta.name.removesuffix('.binding.json')
    same(merge['receipt'],sha(log(stem,'json')),'merge receipt')
    same(merge['source'],sha(get(meta)['program']),'merge program')
    runs['merged']=timing(stem)
    nanoda={}
    for mode in ('intact','type','value','page','full'):
        records=[h for h in b.glob('pass-nano-*.json') if get(h)['params'][:2]==[ex,mode] and get(h)['build']==build]
        need(len(records)==1,('Nanoda test',mode,records))
        r=get(records[0]);tag='external/nano-'+mode+'-'+r['token']
        a=timing(tag,101 if mode in ('type','value','page') else 0)
        note_=get(log(tag+'.binding','json'))
        same(a['sha'],note_['receipt'],'Nanoda receipt')
        same(note_['evidence'],w['graph'],'same alignment')
        same(note_['verifier'],sha(NANO),'verifier')
        same(note_['build'],build,'same build')
        same(note_['cfg'],sha(log(tag+'.config','json')),'configuration')
        target=data['hash'] if mode=='full' else link['controls'][mode]
        same(note_['packet_sha'],target,'stream')
        same(sha(Path(note_['packet'])),target,'stream bytes')
        if mode=='full':
            same(note_['roots'],ROOTS,'Nanoda names')
            same(note_['types'],sha(log(tag+'.types','txt')),'Nanoda fields')
            same(note_['expected'],data['declarations'],'Nanoda declaration count')
            if note_['observation'] is not None:
                same(note_['observation'],sha(log(tag+'.observed','json')),'actual input and workers')
        nanoda[mode]=dict(record=sha(records[0]),time=a,binding=note_)
    return dict(runs=runs,stream=data['hash'],index=sha(index/'index.json'),declarations=data['declarations'],
                expressions=data['expressions'],term_pairs=int(m[3]),partition=data['aggregate'],nanoda=nanoda,
                body_checks=sha(body),merged_audit=sha(audit),merged_scopes=merge['scopes'],unreached_modules=w['no_reached_declaration'],work=build)
def installed_identity():
    pair=[]
    for phase in ('baseline','end'):
        z=get(E/('tool-'+phase+'.json'))
        raw=verify_receipt(z['log'])
        same(z['sha'],sha(log(z['log'],'json')),'tool evidence')
        same(z['raw'],raw['stdout_sha'],'tool report')
        same(sha(E/z['manifest']),z['manifest_sha'],'tool record')
        r=get(E/z['manifest'])
        same(sha(B/'tool_identity.py'),r['script'],'tool census')
        same(r['initial_release'],sha(E/'clean.json'),'executables')
        need(not r['newer_than_first_run'] and r['entries']==len(r['tree'])==15559,'metadata')
        same(r['sha'],z['digest'],'tree digest')
        for k,v in r['tree'].items():
            f=T/k
            a=f.stat()
            need(f.resolve()==f and v[1:]==[a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns],('stale library',k))
        pair.append(z)
    same(pair[0]['digest'],pair[1]['digest'],'installation before/after')
    return pair
def main(label,wtag):
    lock=batchlock()
    prerequisite()
    ledger=sha(E/'compiled.ndjson');build=sha(E/'built.json')
    gates=check_gates(ledger,build)
    official=official_coverage(gates['first'],gates['last'],gates['checks']['axioms']['end'])
    other=cross_checks(build,gates['root_axioms'],wtag)
    checks=[*other['runs'].values(),*[v['time'] for v in other['nanoda'].values()]]
    need(all(r['end']<gates['last'] for r in checks),'final identity must be checked last')
    report=dict(utc=utc(),sources=PLAN['sha256'],plan=sha(E/'plan.json'),work=build,ledger=ledger,
        toolchain=SCOPE['tools'],roots=ROOTS,checks=gates,official=official,independent=other,
        scripts={p.name:sha(p) for p in B.glob('*.py')},inputs=sha(E/'check-sources.json'),
        installation=installed_identity(),build_timing=sha(E/'resources-444.json'),
        cache=sha(E/'ltars.json'),vendor=sha(E/'vendor.json'),pins=sha(E/'dependencies.lock.json'))
    file=E/('consistency-'+label+'.json')
    put(file,report)
    print('CONSISTENCY PASS',label,sha(file),len(ROOTS),other['declarations'],other['term_pairs'])
if __name__=='__main__':main(*sys.argv[1:])
