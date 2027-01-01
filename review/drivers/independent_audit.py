"""Reread the independent records using resource accounting in bytes."""
from control import *
import external as ext
import witness

CROSS=['graph','missing','substitution','export','pair','index','alter','cross']
def timing(tag,code=0):
    r=verify_receipt(tag,code)
    same(r['supervisor'],sha(B/'guard.py'),'monitor')
    return dict(tag=tag,end=r['end']['utc'],start=r['start']['utc'],wall=r['elapsed'],rss=r['peak'],
                exit=code,sha=sha(log(tag,'json')))
def one(folder,pattern,expected):
    files=[f for f in folder.glob(pattern) if all(get(f).get(k)==v for k,v in expected.items())]
    need(len(files)==1,('expect unique successful record',pattern,files))
    return files[0]
def cross_checks(build,ax,wtag):
    b=ext.BASE
    runs={};info={}
    for action in CROSS:
        f=one(b,'pass-'+action+'-*.json',{'build':build,'action':action})
        c=get(f);info[action]=c
        same(c['code'],sha(B/'external.py'),'external driver')
        same(c['common'],sha(B/'control.py'),'shared controls')
        same(c['supervisor'],sha(B/'guard.py'),'external supervisor')
        same(c['packet'],sha(B/'packet.py'),'packet driver')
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
        cfg=get(log(tag+'.config','json'))
        need(cfg['use_stdin'] and cfg['num_threads']==note_['workers'] and cfg['stack_size_bytes']==536870912 and
             cfg['unpermitted_axiom_hard_error'] and cfg['permitted_axioms']==sorted(STANDARD) and
             not cfg.get('unsafe_permit_all_axioms',False),'invalid Nanoda options')
        same(get(log(tag,'json'))['argv'][5:],[str(NANO),str(log(tag+'.config','json'))],'Nanoda argv')
        same(r['params'],[ex,mode,str(note_['workers'])],'controlled workers')
        if mode in ('type','value','page'):
            need('assertion failed: self.def_eq(u, v)' in log(tag,'err').read_text() and
                 'no errors' not in readlog(tag),'wrong rejection')
        else:
            same(readlog(tag).strip(),f"Checked {note_['expected']} declarations with no errors",'Nanoda text')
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
