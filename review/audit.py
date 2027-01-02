#!/usr/bin/env python3
"""Read a portable record independently of the computing worker.

No artifact-supplied code is run. Read against a trusted source checkout.
A valid archive is evidence of recorded computations, not a local replay.
"""
from pathlib import Path
import argparse, json, os, re, sys, tempfile, subprocess as sp
from collections import Counter
from datetime import datetime
import math
sys.path.insert(0,str(Path(__file__).resolve().parent))
import source
from records import *
Q='gates/current-'
N='negative/current-'
GOOD='headers routeheads axioms original slot types weights extra arithmetic Equality SecantAudit StreamAudit pairs'.split()
BAD='typesbad weightsbad extrabad RejectedEquality'.split()
CASE0='original openHole extraAxiom Sound-compile Planted-compile Sound-ordinary Sound-fresh'.split()
CASE1='removed weaker Width.lean MissingBlock.lean Planted-ordinary Planted-fresh'.split()
QUOTED=['FormalConjecturesForMathlib.Geometry.2d','FormalConjecturesForMathlib.Geometry.3d']
PARENTS=['FormalConjecturesForMathlib.Combinatorics.Ramsey', 'FormalConjecturesForMathlib.Combinatorics.StableMarriage',
         'FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet','FormalConjecturesForMathlib','FormalConjecturesUtil']
TOOL='@TOOLCHAIN/bin/'
PROJECT='@WORK/proof/project'
OUT=PROJECT+'/.lake/build/lib/lean'
EXT_PATH=['@TOOLCHAIN/lib/lean','@WORK/proof/vendor']
D=HERE/'drivers'
STAMP='erdos-170-session-1'
def require_digest(d):
    need(type(d)==str and re.fullmatch(HEX,d),'SHA-256 syntax')
    return d
def unique(pairs):
    d=dict(pairs)
    need(len(pairs)==len(d),'repeated JSON key')
    return d
def loads(b):
    def invalid(x):raise ValueError(x)
    return json.loads(b,object_pairs_hook=unique,parse_constant=invalid)
def text_value(data,large=False):
    require_digest(data['raw'])
    need(type(data['bytes'])==int and data['bytes']>=0,'byte size')
    if large:
        need(set(data)=={'bytes','raw'} and data['bytes']>0,'large object')
        return
    need(set(data)=={'bytes','raw','text','portable'},'observation schema')
    b=data['text'].encode('utf-8')
    need(digest(b)==data['portable'],'portable digest')
    if data['raw']==data['portable']:
        need(data['bytes']==len(b),'byte count')
    else:
        need(re.search(rb'@(?:WORK|HOME|TEMPDIR|PYTHON|NANODA|SOURCE|TOOLCHAIN|DEPENDENCIES)',b),'undocumented transformation')
    return data['text']
def processes_read(src):
    result={}
    for line in src.read_bytes().splitlines():
        p=loads(line)
        key=p['tag']
        need(key not in result and set(p)=={'tag','log','err','json'},'duplicate or malformed process')
        out=text_value(p['log'],key=='external/export-proof')
        err=text_value(p['err'])
        a=loads(text_value(p['json']))
        need(a['stdout_sha']==p['log']['raw'] and a['stderr_sha']==p['err']['raw'],('stream digest',key))
        need(a['stop'] is None and 0<a['peak']<=a['rss_limit'] and 0<a['elapsed']<=a['seconds_limit'],'resource guard')
        need(a['user_seconds']>=0 and a['system_seconds']>=0 and
             a['cpu_seconds']==a['user_seconds']+a['system_seconds'],'CPU accounting')
        need(a['environment']['LEAN_NUM_THREADS']=='1' and a['environment']['LEAN_ABORT_ON_PANIC']=='1','environment')
        need(a['supervisor']==sha(D/'guard.py'),'monitor')
        prefix=['/usr/bin/time','-l','/usr/bin/nice','-n','0']
        if a.get('platform_driver'):
            prefix=['/usr/bin/time','-f','LINUX_RUSAGE maxrss_kib=%M user=%U sys=%S status=%x','/usr/bin/env','--']
            need(a['platform_driver']==sha(D/'linux_guard.py'),'Linux monitor')
        need(a['argv'][:5]==prefix,'resource monitoring command')
        need(datetime.fromisoformat(a['end']['utc'])>=datetime.fromisoformat(a['start']['utc']),'process times')
        result[key]=(a,out,err,p['json']['raw'])
    return result
def require_count(metrics,expected):
    for k,v in expected.items():need(type(metrics.get(k))==type(v) and metrics[k]==v,('expected',k,v))
def header(folder):
    observations=loads((folder/'observations.json').read_bytes())
    for item in observations.values():text_value(item)
    return observations
def value(obs,key):return loads(obs[key]['text'])
def raw(obs,key):return obs[key]['raw']
def config(obs):
    c=value(obs,'settings.json')
    need(c['mode']=='clean' and c['platform'] in ('linux','apple'),'profile')
    need(c['tools']==val(HERE/'spec'/(c['platform']+'-tools.json')),'Lean executables')
    need(require_digest(c['lean_library_sha256'])==ed.library_record(c['platform'])['library_sha256'],'standard library manifest')
    require_count(c,dict(sources=ed.SOURCES,objects=ed.OBJECTS,vendor='21cebb6d6c8384b6a37ca5ca501ffa330ceb51d757ccec0a8ed4ae7cccfdcf20'))
    b=c['nanoda_build']
    require_count(b,dict(revision=ed.kernel.REVISION,origin=ed.kernel.ORIGIN,driver=sha(HERE/'nanoda.py'),
                     inventory=sha(ed.kernel.SPEC),binary=c['nanoda_sha256'],lock=val(ed.kernel.SPEC)['Cargo.lock'],locked=True,release=True))
    require_digest(b['binary'])
    return c
def proof_command(k,n):
    part=n.replace('.','/')
    if k=='build':
        pretty=['-Dpp.unicode.fun=true'] if n=='FormalConjecturesForMathlib.Computability.TuringMachine.Notation' else []
        return [TOOL+'lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',*pretty,'-o',
                '.lake/build/lib/lean/'+part+'.olean',part+'.lean']
    quoted=n[:-2]+'«'+n[-2:]+'»' if n in QUOTED else n
    return [TOOL+'leanchecker','-v',*(['--fresh'] if k=='fresh' else []),quoted]
def ledger(folder,kind,obs,ps,plan,outputs):
    stem='compiled' if kind=='build' else kind
    f=folder/(stem+'.ndjson')
    receipt='built.json' if kind=='build' else kind+'-pass.json'
    summary=value(obs,receipt)
    names=[ROOT_MODULE] if kind=='fresh' else plan['order']
    require_count(summary,dict(stage=kind,mode='clean',checked=len(names),ledger=sha(f),
                              plan=sha(HERE/'spec/plan.json'),settings=raw(obs,'settings.json')))
    rows=[loads(row) for row in f.read_bytes().splitlines()]
    need(Counter(r['name'] for r in rows)==Counter(names),(kind,'exact inventory'))
    ends={};warnings=[]
    for r in rows:
        n=r['name'];tag=kind+'/'+n
        proc,out,err,dg=ps[tag]
        expected=proof_command(kind,n)
        search=[*EXT_PATH,OUT+'/'+n.replace('.','/'),OUT] if kind=='ordinary' and n in PARENTS else [OUT,*EXT_PATH]
        need(proc['exit']==0 and proc['argv'][5:]==expected and proc['cwd']==PROJECT and
             proc['environment']['LEAN_PATH']==':'.join(search),('command',tag))
        if kind!='build':
            need(out=='replaying '+expected[-1]+(' with --fresh' if kind=='fresh' else '')+'\n',('replay',tag))
        else:
            need(all(a in ends and ends[a]<=r['start'] for a in plan['sources'][n]['own']),('chronology',n))
            lines=out.splitlines()
            for i,l in enumerate(lines):
                if 'warning:' in l:warnings.append((n+'.log',l,l.split('warning:',1)[1].strip() or lines[i+1].strip()))
        need(not any(key in out+'\n'+err for key in ('sorryAx','error:','PANIC','[fatal]','uses ' + chr(96)+'sorry'+chr(96),
                    'Lean.ofReduceBool','Lean.ofReduceNat','Segmentation fault')),('diagnostic',tag))
        require_count(r,dict(tag=tag,src=plan['sources'][n]['source'],receipt=dg,outputs=outputs[n],
               start=proc['start']['utc'],end=proc['end']['utc'],elapsed=proc['elapsed'],rss=proc['peak'],
               cpu_seconds=proc['cpu_seconds'],stdout=proc['stdout_sha'],stderr=proc['stderr_sha']))
        ends[n]=r['end']
    require_count(summary,dict(started=min(v['start'] for v in rows),ended=max(v['end'] for v in rows),
               elapsed_sum=sum(v['elapsed'] for v in rows),cpu_seconds=sum(v['cpu_seconds'] for v in rows),
               maximum_rss=max(v['rss'] for v in rows),reviewed_warnings=len(warnings)))
    if kind=='build':
        need(Counter(warnings)==Counter((k,l,d.strip()) for k,l,d in val(HERE/'spec/warnings.json')),'reviewed diagnostics')
        require_count(summary,dict(compiled=2749,outputs=13745,project_cache_restores=0,sources=ed.SOURCES,objects=ed.OBJECTS))
    else:
        require_count(summary,dict(build=raw(obs,'built.json'),resolution=raw(obs,'resolution-pass.json')))
    return set(kind+'/'+n for n in names)
def check_quality(o,ps,plan):
    q=value(o,'quality.json')
    wanted={**{Q+k:0 for k in GOOD},**{Q+k:1 for k in BAD},**{N+k:0 for k in CASE0},**{N+k:1 for k in CASE1}}
    need(set(wanted)==set(q['receipts']) and len(wanted)==30,'diagnostic count')
    for key,code in wanted.items():
        a,out,err,h=ps[key]
        need(a['exit']==code and q['receipts'][key]==h,('expected outcome',key))
        if key.startswith(Q) and key!=Q+'pairs':
            m=value(o,key+'.pass.json')
            require_count(m,dict(tag=key,proof=sha(HERE/'spec/plan.json'),ledger=value(o,'built.json')['ledger'],supervisor=sha(D/'guard.py'),common=sha(D/'control.py'),receipt=h))
    for label,marker in [('extraAxiom','Ruler170.Question.negativeShortcut'),('openHole','sorryAx'),
                         ('Planted-ordinary',"while replaying declaration 'planted"),('Planted-fresh',"while replaying declaration 'planted")]:
        _,out,err,_=ps[N+label]
        need(marker in out+err,('reason',label))
    expected=(ROOT/'checks/candidates/ReadPairs.expected').read_bytes()
    need(ps[Q+'pairs'][1].encode()==expected,'evaluated pairs')
    need(len(q['controls'])==len(set(q['controls']))==11 and set(q['functional_cases'])==set(CASE0+CASE1),'control set')
    for case in q['controls']:
        h=value(o,'neg-current-'+case+'.json')
        require_count(h,dict(test=case,code=sha(D/'adversarial.py'),common=sha(D/'control.py'),build=raw(o,'built.json'),
                       fixture=sha(D/'negative/fixtures.json')))
    names=[s.split('\t')[1] for s in (D/'checks/roots.tsv').read_text().splitlines()]
    ax=value(o,Q+'axioms.roots.json')
    need(len(names)==len(ax)==170 and set(names)==set(ax) and sorted({a for vs in ax.values() for a in vs})==AXIOMS,'allowed axioms')
    require_count(q,dict(build=raw(o,'built.json'),roots=names,axioms=raw(o,Q+'axioms.roots.json'),
             spec=raw(o,Q+'original.comparison.json'),closure=raw(o,Q+'headers.span.json'),
             resolution=raw(o,'resolution-pass.json'),evaluated_pairs=digest(expected)))
    original=value(o,Q+'original.comparison.json')
    require_count(original,dict(source=plan['statement'],outside_search_path=True,
            definitions='d9732088bdc35b198ed92e8bb3714c197f6dda3853f937333591318ea2929f64',
            question='lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer)'))
    cl=value(o,Q+'headers.span.json')['closures']
    need({k:len(v) for k,v in cl.items()}=={ROOT_MODULE:2749,'Ruler170.FocusDetermination':2732,
         'Ruler170.FocusQuestion':2736,'Ruler170.WeightRule':17,'Ruler170.FastSigns':372} and
         set(cl[ROOT_MODULE])==set(plan['order']),'header closures')
    res=value(o,'resolution-pass.json')
    need(set(res['trials'])==set(PARENTS+QUOTED),'special names')
    require_count(res,dict(tool=config(o)['tools']['leanchecker'],ledger=value(o,'built.json')['ledger'],
        modules=raw(o,'resolution.tsv'),verifier=sha(D/'companion/CheckResolution.lean'),driver=sha(D/'resolution.py'),
        build=raw(o,'built.json')))
    for name,t in res['trials'].items():
        a,out,err,h=ps[t['tag']]
        need(a['exit']==0 and t['count']==14457 and t['selection']==[name] and h==t['sha'] and
             out.replace('«2d»','2d').replace('«3d»','3d').splitlines()[-3:]==['RESOLVED\t14457','SELECT\t'+name,'SINGLE\t'+name],
             ('selected name',name))
    return set(wanted)|set(t['tag'] for t in res['trials'].values())

def seed(folder):
    expected=(HERE/'seeds/Seed.sha256').read_text().strip()
    x=val(folder/'seed.json')
    require_count(x,dict(result='passed',schema='erdos-170-seed-1',bytes=1343779,lines=877,
        controls={'input':11,'output':5,'matrix':2},sha256=expected))
    from fractions import Fraction
    rows=x['matrices']
    need(len(rows)==2,'seed matrices')
    for record,num in zip(rows,[276899,163849],strict=True):
        norm,defect=map(Fraction,[record['row_norm'],record['residual']])
        need(0<=defect<=Fraction(1,10**7) and 0<=norm<=Fraction(num,100000)
             and defect+400*(1+2*norm)*Fraction(1,10**10)<=Fraction(1,10**6),'matrix')
def supplement(folder,cfg):
    f=folder/'supplement.json'
    sub=val(f)
    require_count(sub['inputs'],dict(products_sha256=ed.OBJECTS,lean_sha256=cfg['tools']['lean'],
            leanexport_sha256=cfg['tools']['leanexport'],vendor_sha256=cfg['vendor'],
            nanoda_revision=ed.kernel.REVISION,nanoda_sha256=cfg['nanoda_sha256']))
    sp.run([sys.executable,'-IB',HERE/'supplement/receipt.py','--receipt',f],check=True)
def sampled(note,seen,tag,command,platform):
    """Match the sampled worker group and the three streams to this invocation."""
    pid=seen['pid']
    count=note['workers']
    frames=seen['frames']
    need(type(pid)==int and pid>0 and type(count)==int and count>0 and
         len(frames)==count+1 and seen['config']==note['cfg'],'worker sample')
    start=datetime.fromisoformat(command['start']['utc'])
    end=datetime.fromisoformat(command['end']['utc'])
    need(start<=datetime.fromisoformat(seen['utc'])<=end,'worker sample time')
    base='@WORK/proof/evidence/'+tag
    fds=[note['packet'],base+'.log',base+'.err']
    if platform=='apple':
        need(all(len(r)==4 and r[0]==str(pid) for r in frames) and
             sum(math.isfinite(float(r[2])) and float(r[2])>0 for r in frames)>=count,'worker activity')
        actual=[item[1:] for item in seen['fds'] if item.startswith('n')]
    elif platform=='linux':
        names={r['name'] for r in frames if r['tid']!=pid and r['ticks']>0}
        need(names=={'thread_'+str(i) for i in range(count)} and
             {r['tid'] for r in frames if r['tid']==pid}=={pid} and seen['ticks_per_second']>0,'worker activity')
        actual=seen['fds']
    else:raise ValueError('unknown platform')
    need(actual==fds,'worker streams')
def independent(o,ps,folder,cfg):
    info=value(o,'independent.json')['audit']
    inventory=val(folder/'stream-inventory.json')
    stream='37e21ec932e77679c66b1f38c5e3d04ed6be3eebf0710ed332aac7c8e2075ba2'
    require_count(info,dict(work=raw(o,'built.json'),stream=stream,declarations=118289,expressions=19773237))
    timings=info['runs']
    need(set(timings)==set('graph missing substitution export pair index alter cross merged'.split()),'independent steps')
    def ran(r,code):
        k=r['tag']
        cmd,out,err,h=ps[k]
        require_count(r,dict(exit=code,sha=h,start=cmd['start']['utc'],end=cmd['end']['utc'],wall=cmd['elapsed'],rss=cmd['peak']))
        need(cmd['exit']==code,'independent status')
        for ext,expected in [('json',h),('log',cmd['stdout_sha']),('err',cmd['stderr_sha'])]:
            need(inventory[k+'.'+ext]['sha256']==expected,'stream metadata')
        return out,err
    expected=set()
    for label,time in timings.items():
        expected.add(time['tag'])
        ran(time,int(label in ('missing','substitution','alter')))
    s=info['static']
    expected.add(s['tag'])
    need('STATIC CONTROLS PASS 170 ' in ran(s,0)[0],'static controls')
    klass=[a.split('\t') for a in (D/'checks/roots.tsv').read_text().splitlines()]
    targets=[n for k,n in klass]
    proofs=[n for k,n in klass if k!='def']
    graph=ps[timings['graph']['tag']][1]
    need([list(t) for t in re.findall(r'^ROOT (\w+) (.+)$',graph,re.M)]==klass,'classified roots')
    for suffix in ('exact copy accepted','altered type rejected declTypeMismatch','altered proof rejected declTypeMismatch'):
        need([l.split()[1] for l in graph.splitlines() if l.startswith('CONTROL ') and l.endswith(suffix)]==proofs,'theorem mutations')
    need(graph.strip().endswith('GRAPH PASS 170 113 118289'),'graph size')
    for label,target in [('missing','Ruler170.Question.erdos170'),('substitution','Ruler170.Balanced.seven')]:
        _,out,err,_=ps[timings[label]['tag']]
        need('falta conclusión obligatoria '+target in out+err,'wrong graph control')
    packet=ps[timings['export']['tag']][0]
    need(packet['stdout_sha']==stream and packet['argv'][5:]==[TOOL+'leanexport',ROOT_MODULE,'--',
           'Ruler170.Focus.Lite.Path.Section13.paidS13',*targets],'primary packet selection')
    need(inventory['external/export-proof.log']==dict(bytes=1399225514,sha256=stream),'export size')
    x=value(o,'external/export-proof.checked.json')
    link=value(o,'external/aligned-proof.json')
    need(x['hash']==stream and x['declarations']==118289 and x['expressions']==19773237 and
         x['aggregate']==info['partition'] and x['tables']['nodes.tsv']==inventory['external/graph-primary/nodes.tsv']['sha256']
         and link['results']==raw(o,'external/export-proof.checked.json') and
         link['axioms']==value(o,'quality.json')['axioms'],'graph and packet')
    cross=ps[timings['cross']['tag']][1].strip().splitlines()[-1]
    need(info['term_pairs']==45777113 and cross==f"CROSS PASS 118289 19773237 {info['term_pairs']}",'interpreted terms')
    need('natural differs ' in ''.join(ps[timings['alter']['tag']][1:3]),'literal control')
    m=value(o,'external/merged-summary-duplicate.json')
    require_count(m,dict(different_used=[],duplicate_roots=[],own_axiom_modules=[],nodes=x['tables']['nodes.tsv'],
                         build=raw(o,'built.json'),scopes=info['merged_scopes']))
    need(m['scopes'][ROOT_MODULE]['own']==2749 and info['merged_audit']==raw(o,'external/merged-summary-duplicate.json'),'merged environment')
    b=value(o,'external/body-paths-body.json')
    require_count(b,dict(stream=stream,body_only=True,issues=[],packets=594,proof=raw(o,'built.json'),
                       graph=raw(o,'external/aligned-proof.json'),program=sha(D/'witness.py')))
    need(b['walks'] and b['direct'] and b['root_owners'].keys()==set(targets) and
         info['body_checks']==raw(o,'external/body-paths-body.json'),'proof body audit')
    need(set(info['nanoda'])==set('intact type value page full'.split()),'second kernel tests')
    for mode,d in info['nanoda'].items():
        bad=mode in ('value','type','page')
        k=d['time']['tag'];expected.add(k)
        out,err=ran(d['time'],101 if bad else 0)
        note=d['binding'];options=value(o,k+'.config.json')
        need(note==value(o,k+'.binding.json') and note['packet_sha']==(stream if mode=='full' else link['controls'][mode])
            and note['cfg']==raw(o,k+'.config.json') and note['verifier']==cfg['nanoda_sha256'],'second kernel inputs')
        require_count(options,dict(permitted_axioms=AXIOMS,use_stdin=True,num_threads=note['workers'],
                                   stack_size_bytes=536870912,unpermitted_axiom_hard_error=True))
        need(not options.get('unsafe_permit_all_axioms',False),'axioms disabled')
        proc=ps[k][0]
        nn='@WORK/proof/evidence/'+k
        need(proc['argv'][5:]==['@NANODA',nn+'.config.json'] and proc['cwd']==PROJECT,'second kernel invocation')
        inp='@WORK/proof/evidence/external/export-proof.'+('log' if mode=='full' else mode+'.ndjson')
        require_count(note,dict(receipt=ps[k][3],build=raw(o,'built.json'),evidence=raw(o,'external/aligned-proof.json'),
                                packet=inp,expected=118289 if mode=='full' else 1099))
        require_count(options,dict(nat_extension=True,string_extension=True,print_success_message=True,print_axioms=mode=='full'))
        if bad:
            need('assertion failed: self.def_eq(u, v)' in err and 'no errors' not in out,'wrong rejection')
        else:
            c=118289 if mode=='full' else 1099
            need(out.strip()==f'Checked {c} declarations with no errors','kernel check')
        if mode=='full':
            need(note['roots']==targets==options['pp_declars'] and note['observation']==raw(o,k+'.observed.json'),'declaration set')
            need(note['types']==raw(o,k+'.types.txt') and options['pp_output_path']==nn+'.types.txt'
                 and options['pp_to_stdout'] is False,'printed declaration binding')
            sampled(note,value(o,k+'.observed.json'),k,proc,cfg['platform'])
            types=o[k+'.types.txt']['text']
            need(re.findall(r'^(?:theorem|def|inductive) ([^\s{]+?)(?:\.\{[^}]*\})? ',types,re.M)==targets,'printed declarations')
            need(sorted(re.findall(r'^axiom ([^\s{]+?)(?:\.\{[^}]*\})? ',types,re.M))==AXIOMS,'second kernel axioms')
    need(set(ps)==expected,'extra or missing process')
    supplement(folder,cfg)
def audit_trace(report,observations):
    stage=report['stage']
    fields=report['detail']
    order={
        'lean':['kernel','setup','build','gates','seeds','ordinary','inventory'],
        'independent':['precheck','documents','numerals','seven','evaluator','declarations','article','supplement','supplement-audit','independent','inventory'],
        'arithmetic':['arithmetic'],
        'fresh':['precheck','fresh','inventory'],
        'close':['reread','close','supplement-audit','arithmetic-audit','inventory']
    }[stage]
    if stage=='lean' and 'fetch' in fields:order.insert(0,'fetch')
    need(set(fields)==set(order),('stage operations',stage))
    traces={k for k in observations if k.startswith('trace/')}
    need(traces=={'trace/'+name+'.log' for name in order},'transcripts')
    left=datetime.fromisoformat(report['started'])
    right=datetime.fromisoformat(report['completed'])
    for name in order:
        details=fields[name]
        need(set(details)=={'code','start','end','transcript'},('stage schema',name))
        require_count(details,dict(code=0,transcript=raw(observations,'trace/'+name+'.log')))
        t=datetime.fromisoformat(details['start'])
        u=datetime.fromisoformat(details['end'])
        need(left<=t<=u<=right,('order',stage,name))
        left=u
def audit_sources(obs):
    x=value(obs,'check-sources.json')
    files=index(D)
    files['companion/ReadPairs.expected']=sha(ROOT/'checks/candidates/ReadPairs.expected')
    expected=dict(files=files,settings=raw(obs,'settings.json'),plan=sha(HERE/'spec/plan.json'),
                  warnings=sha(HERE/'spec/warnings.json'))
    for tag in ('headers','objects'):
        expected[tag]=digest((json.dumps(ed.read(HERE/'spec'/(tag+'.json.gz')),sort_keys=True,indent=2)+'\n').encode())
    need(x==expected,'build driver and data manifest')
def bound(folder,stage,base,parents):
    report=loads((folder/'report.json').read_bytes())
    require_count(report,dict(schema=STAMP,result='passed',stage=stage,verification=base,parents=parents))
    need(datetime.fromisoformat(report['completed'])>datetime.fromisoformat(report['started']),'stage timestamps')
    listed=index(folder)
    for k in ('report.json','REPORT.md','SHA256SUMS'):listed.pop(k)
    need(report['inventory']==listed,'report entries')
    for k in listed:clean_bytes((folder/k).read_bytes())
    return report
def verify_one(folder,stage,base,parents):
    report=bound(folder,stage,base,parents)
    o=header(folder)
    audit_trace(report,o)
    if stage=='arithmetic':
        from arithmetic import audit_export
        audit_export(folder)
        return
    cfg=config(o)
    b=value(o,'built.json')
    require_count(b,dict(checked=2749,compiled=2749,outputs=13745,mode='clean',project_cache_restores=0,
                 sources=ed.SOURCES,objects=ed.OBJECTS,settings=raw(o,'settings.json')))
    if stage=='close':
        supplement(folder,cfg)
        require_count(value(o,'reread.json'),dict(build=raw(o,'built.json'),ordinary=raw(o,'ordinary-pass.json'),
            fresh=raw(o,'fresh-pass.json'),resolution=raw(o,'resolution-pass.json')))
        require_count(value(o,'quality-closed.json'),dict(quality=raw(o,'quality.json'),independent=raw(o,'independent.json')))
    else:
        ps=processes_read(folder/'processes.jsonl')
        if stage=='independent':
            import article, documents, declarations, numerals, digit_check, evaluator
            log=o['trace/documents.log']
            need(log['raw']==log['portable'],'altered document transcript')
            documents.check(log['text'])
            log=o['trace/numerals.log']
            need(log['raw']==log['portable'],'altered enclosure transcript')
            numerals.check(log['text'])
            log=o['trace/seven.log']
            need(log['raw']==log['portable'],'altered digit transcript')
            digit_check.check(log['text'])
            log=o['trace/evaluator.log']
            need(log['raw']==log['portable'],'altered evaluator transcript')
            evaluator.check(log['text'])
            log=o['trace/declarations.log']
            need(log['raw']==log['portable'],'altered axiom transcript')
            declarations.check(log['text'])
            log=o['trace/article.log']
            need(log['raw']==log['portable'],'altered article transcript')
            article.check(log['text'],cfg['nanoda_sha256'])
            independent(o,ps,folder,cfg)
            return
        plan,_,_=ed.spec()
        outputs=ed.read(HERE/'spec/objects.json.gz')
        if stage=='lean':
            audit_sources(o)
            need(value(o,'nanoda-build.json')==cfg['nanoda_build'] and raw(o,'nanoda-build.log')==cfg['nanoda_build']['log'],'Nanoda build')
            tags=ledger(folder,'build',o,ps,plan,outputs)
            tags|=ledger(folder,'ordinary',o,ps,plan,outputs)
            tags|=check_quality(o,ps,plan)
            need(set(ps)==tags and len(ps)==5535,'process coverage')
            seed(folder)
        elif stage=='fresh':
            need(ledger(folder,'fresh',o,ps,plan,outputs)==set(ps),'full replay')
            fresh=value(o,'fresh-pass.json')
            require_count(fresh,dict(root=ROOT_MODULE,ordinary=raw(o,'ordinary-pass.json')))
            need(fresh['started']>=value(o,'ordinary-pass.json')['utc'],'out of order')
        else:raise ValueError(stage)
def verify_set(location,last,base):
    need(last in STAGES,'unknown stage')
    saved={};seen={}
    with tempfile.TemporaryDirectory() as tmp:
        for stage in (*ORDER[last],last):
            path=location/stage_names(stage)
            folder=Path(tmp)/stage
            unpack(path,folder)
            parents={k:saved[k] for k in ORDER[stage]}
            verify_one(folder,stage,base,parents)
            saved[stage]=dict(packet=sha(path),report=sha(folder/'report.json'))
            observations=header(folder)
            for k,entry in observations.items():
                if k.startswith('trace/'):continue
                need(seen.setdefault(k,entry['raw'])==entry['raw'],('record changed across stages',k))
            if (folder/'supplement.json').exists():
                s=sha(folder/'supplement.json')
                need(seen.setdefault('supplement',s)==s,'supplement changed')
            print('RECORD PASS',stage,saved[stage]['packet'],flush=True)
    return saved
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder',required=True,type=Path)
    p.add_argument('--stage',choices=STAGES,required=True)
    p.add_argument('--commit')
    p.add_argument('--run')
    a=p.parse_args()
    base=dict(source=source.verify(a.commit),run=a.run)
    verify_set(a.folder.resolve(),a.stage,base)
if __name__=='__main__':main()
