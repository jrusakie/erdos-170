"""Hosted verifier for the JIT job's evidence. No code from the evidence is executed."""
from pathlib import Path
import json
import os
import sys
import zlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit as a
from audit import D, digest, need, read, sha

STEPS=set('static graph export missing substitution pair merged index body nano-intact nano-type nano-value nano-page alter cross nano-full'.split())
FILES={'official/fresh.json','official/fresh.log','official/fresh.err','fresh.ndjson','fresh-pass.json',
       'external/linux-start.json','independent-pass.json','linux-gates-end.json','resolution-end.json',
       'linend-verified.json','consistency-linux.json','cloud-final.json'}|{'external/steps/'+k+'.json' for k in STEPS}

def validate(d):
    need(set(d)==FILES and all(isinstance(s,str) for s in d.values()),'fixed report schema')
    j=lambda key:json.loads(d[key+'.json'])
    h=lambda key:digest(d[key+'.json'].encode())
    fresh=j('fresh-pass')
    receipt=h('official/fresh')
    r=a.check_receipt(d,'official/fresh',receipt,[a.CHECKER,'-v','--fresh',a.TARGET],
                      'replaying '+a.TARGET+' with --fresh\n')
    need(r['seconds_limit']==86400 and 0<r['elapsed']<=86400 and 0<r['peak']<=r['rss_limit']==24*2**30,'resource accounting')
    need(fresh['receipt']==receipt and fresh['ordinary']==D['ordinary-pass.json'] and
         fresh['build']==D['cloud-build-pass.json'] and fresh['target']==a.TARGET,'fresh binding')
    need(fresh['ledger']==digest(d['fresh.ndjson'].encode()) and
         fresh['driver']==read('linux-chain-inputs.json')['run/replay24.py'],'fresh driver')
    entry=json.loads(d['fresh.ndjson'])
    need(entry['sha']==receipt and entry['replayed']==[a.TARGET] and entry['build']==D['built.json'],'full root')
    initial=j('external/linux-start')
    ind=j('independent-pass')
    need(ind['origin']==h('external/linux-start') and ind['fresh']==initial['fresh']==h('fresh-pass')
         and ind['build']==initial['build']==D['cloud-build-pass.json'],'independent origin')
    need(initial['roots']==D['gates/lin-axioms.roots.json'] and initial['gates']==D['linux-gates-pass.json'],'root inventory')
    nano=a.HERE/'nanoda-build.json'
    need(sha(nano)==initial['nanoda'],'Nanoda provenance')
    binary=json.loads(nano.read_bytes())['sha256']
    need(set(ind['steps'])==STEPS,'missing step')
    for k in STEPS:
        path='external/steps/'+k
        step=j(path)
        need(ind['steps'][k]==h(path) and step['name']==k and step['origin']==ind['origin'],'wrong step '+k)
        need(fresh['utc']<=step['end']<=ind['utc'],'step time '+k)
    checks=ind['checks']
    need(checks['work']==D['built.json'] and checks['term_pairs']>0 and checks['declarations']>0,'cross-checks')
    need(checks['merged_scopes'][a.TARGET]['own']==a.COUNT,'merge')
    for mode,code in [('intact',0),('type',101),('value',101),('page',101),('full',0)]:
        row=checks['nanoda'][mode]
        need(row['time']['exit']==code and row['binding']['verifier']==binary and
             row['binding']['receipt']==row['time']['sha'],'Nanoda '+mode)
    full=checks['nanoda']['full']['binding']
    need(full['expected']==checks['declarations'] and full['packet_sha']==checks['stream'] and
         set(full['roots'])==set(read('gates/lin-axioms.roots.json')),'Nanoda input')
    g=j('linux-gates-end')['evidence']
    need(g['initial']==D['linux-gates-pass.json'] and g['resolution']==h('resolution-end'),'final gate')
    need(g['later']==dict(ordinary=D['ordinary-pass.json'],fresh=h('fresh-pass'),independent=h('independent-pass')),'final steps')
    old=read('lin-verified.json')
    new=j('linend-verified')
    need(dict(old,utc=new['utc'])==new,'object inventory changed')
    report=j('consistency-linux')
    final=j('cloud-final')
    need(final['report']==h('consistency-linux') and report['fresh']==receipt,'final digest')
    need(report['statement']==json.loads((a.HERE/'plan.public.json').read_bytes())['statement'],'statement')
    need(report['sources']==a.ABI and report['modules']==report['ordinary']==a.COUNT and report['target']==a.TARGET
         and (report['objects'],report['roots'],report['theorems'])==(13720,170,113),'scope')
    need(set(report['axioms'])==a.PERMITTED and report['nanoda']==binary and
         report['tools']==read('cloud-build-pass.json')['tools'],'verifiers')
    for k in ['declarations','term_pairs']:
        need(report[k]==checks[k],k)
    for k in ['plan.json','compiled.ndjson','built.json','clean.json','linux-chain-inputs.json','cloud-build-pass.json',
              'ordinary.ndjson','ordinary-pass.json','lin-verified.json','linux-gates-pass.json','resolution-pass.json',
              'fresh.ndjson','fresh-pass.json','independent-pass.json','linux-gates-end.json','linend-verified.json','resolution-end.json']:
        need(report['artifacts'][k]==(D[k] if k in D else digest(d[k].encode())),k)
    need(read('ordinary-pass.json')['utc']<=r['start']['utc']<=r['end']['utc']<=fresh['utc']<=ind['utc']<=
         j('resolution-end')['utc']<=new['utc']<=j('linux-gates-end')['utc']<=report['utc']<=final['end'],'chronology')
    return report

def restore():
    data=''.join(os.environ.get('R'+str(i),'') for i in range(4))
    need(0<len(data)<=320000,'missing job output')
    reader=zlib.decompressobj()
    raw=reader.decompress(bytes.fromhex(data),4*1024*1024)
    need(reader.eof and not reader.unused_data and digest(raw)==os.environ['BUNDLE_SHA'],'output integrity')
    bundle=json.loads(raw)
    need(bundle['identity']==dict(commit=os.environ['GITHUB_SHA'],run=os.environ['GITHUB_RUN_ID'],
                                attempt=os.environ['GITHUB_RUN_ATTEMPT']),'Actions identity')
    return bundle,raw

if __name__=='__main__':
    bundle,raw=restore()
    d=bundle['documents']
    report=validate(d)
    need(bundle['start']<=json.loads(d['official/fresh.json'])['start']['utc'],'old fresh receipt')
    a.reject(lambda:validate(dict(d,**{'official/fresh.log':'wrong root\n'})))
    a.reject(lambda:validate({k:v for k,v in d.items() if k!='external/steps/nano-full.json'}))
    dest=Path(os.environ['RUNNER_TEMP'])/'verified-receipts'
    dest.mkdir()
    (dest/'bundle.json').write_bytes(raw)
    for k,v in d.items():
        p=dest/k
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(v.encode())
    md=('# Linux verification record\n\nCommit '+bundle['identity']['commit']+' · run '+bundle['identity']['run']+
        '\n\nThe hosted job checked the 2,744 recorded build and ordinary replay entries and the final receipts. '
        'The full fresh replay and 16 independent steps ran on a self-hosted Clouding machine. '
        'The earlier compilation and ordinary replay predate this run. No external review is implied.\n\n'
        +str(report['declarations'])+' declarations, '+str(report['term_pairs'])+' term pairs and 170 roots.\n\n'
        +'Negative tests rejected an altered replay log and a missing full Nanoda record.\n')
    (dest/'REPORT.md').write_text(md)
    sums=''.join(sha(p)+'  '+str(p.relative_to(dest))+'\n' for p in sorted(dest.rglob('*')) if p.is_file())
    (dest/'SHA256SUMS').write_text(sums)
    print(md)
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as f:
        f.write(md)
