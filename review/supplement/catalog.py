"""Statement fingerprints, dependency inventories and adverse inventory tests."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
from execute import need,sha

HERE=Path(__file__).resolve().parent
TARGETS='0b682c245cda7c6d0b5f3f5289bbebf6cf5aa5cee5e1d918a25549407d11762d'
PRIMARY='8dd95e523c3d1c49b025bc4332cfea6b15e268113937cce5e777743288250899'
PREVIOUS='ee19d91f4b18a7b77683df9c12ae3ca0ce269330766a5a10da8bb7e6f8de836c'
CORE='c882a9ef174bf60769950e67ba223b515f2108ee7bb54df9a4b257681ba4cde0'
EXTRA='158b8cf3cf38da31fb17d99a064cd48299e998d7f95d8e470e71ae32c8af4d35'
SIGNATURES='ffd6807b4bedb3f6b45a4460148931b5f5027658a80fc9946e0c3234a47e696e'
AXIOMS={'propext','Quot.sound','Classical.choice'}
SOURCE='129ca2b3c6c78528ed410e9c980d614e2d7554e01b402b7165d5906644c834b4'
QUESTION='Ruler170.Question.erdos170'
MINIMUM='Erdos170.erdos170.minimum'
READ='Erdos170.erdos170.read327'
VALUE='Ruler170.Exact.Short.answer'
FOCUS='Erdos170.erdos170.determination'
PREVIOUS_VALUE='Erdos170.erdos170.answer'
AMOUNT='Ruler170.Rapid.amount'

def paths(path):
    return [l.split('\t') for l in path.read_text(encoding='utf-8').splitlines()]

def keyed(rows):
    out={}
    for key,*v in rows:
        need(key not in out,'duplicate declaration')
        out[key]=tuple(v)
    return out

def inventory():
    for path,expected in [('primary.tsv',PRIMARY),('previous.tsv',PREVIOUS),('targets.tsv',TARGETS)]:
        need(sha(HERE/path)==expected,'changed inventory '+path)
    primary=keyed((n,k) for k,n in paths(HERE/'primary.tsv'))
    previous=keyed((n,k) for k,n in paths(HERE/'previous.tsv'))
    out=keyed(paths(HERE/'targets.tsv'))
    need(len(out)==911 and len(primary)==170 and len(previous)==682,'expected inventories')
    need([n for n,(_,_,r,_) in out.items() if r=='primary']==list(primary),'primary list')
    need({n:(k,) for n,(k,_,_,h) in out.items() if h=='legacy'}==previous,'prior inventory')
    need(all(out[n][0]==('def' if k=='def' else 'thm') for n,(k,) in primary.items()),'primary kind')
    return out

def sources(project,targets):
    paths={Path(m.replace('.','/')+'.lean') for k,m,role,age in targets.values()}
    need(all((project/p).is_file() for p in paths),'owner source')
    # Only the project sources are part of the mathematical source manifest.
    files={}
    for root in [project]+[project/p for p in ('Ruler170','FormalConjecturesForMathlib',
                                                'FormalConjecturesUtil','SparseRulers')]:
        for f in (root.glob('*.lean') if root==project else root.rglob('*.lean')):
            need(not f.is_symlink() and f.resolve()==f,'symbolic link in source path')
            files[f.relative_to(project).as_posix()]=sha(f)
    h=hashlib.sha256(''.join(f'{v}  {k}\n' for k,v in sorted(files.items())).encode()).hexdigest()
    need(h==SOURCE and len(files)==2749,'mathematical source manifest')
    return h

def digest(record):
    return hashlib.sha256(json.dumps(record,ensure_ascii=False,separators=(',',':'),
                                     allow_nan=False).encode()).hexdigest()

def fingerprints(folder):
    """Compute bottom-up digests without depending on sharing or row numbers."""
    digests=[]
    refs=[]
    for raw in (folder/'terms.ndjson').read_text(encoding='utf-8').splitlines():
        row=json.loads(raw)
        tag=row[0]
        if tag in {'sort','bvar','const','natVal','strVal'}: idx=()
        elif tag in {'app','lam','forallE'}: idx=(1,2)
        elif tag=='proj': idx=(3,)
        elif tag=='letE': idx=(1,2,3)
        else: raise ValueError('unknown expression')
        children=[row[k] for k in idx]
        for k in idx:
            need(type(row[k]) is int and 0<=row[k]<len(digests),'expression ordering')
            row[k]=digests[row[k]]
        refs.append(children)
        digests.append(digest(row))
    roots=[]
    values=[]
    for raw in (folder/'claims.ndjson').read_text(encoding='utf-8').splitlines():
        n,m,k,u,b,t,v=json.loads(raw)
        need(type(b) is bool and type(t) is int and 0<=t<len(digests),'claim header')
        roots.append(t)
        if k=='def':
            need(type(v) is int and 0<=v<len(digests),'definition body')
            roots.append(v)
        else:
            need(k in ('ind','thm') and v is None,'body kind')
        values.append(('.'.join(n),k,'.'.join(m),'forall' if b else 'other',str(len(u)),
                       digest([n,u,digests[t]]),digest([n,u,digests[v]]) if k=='def' else '-'))
    seen=set()
    while roots:
        k=roots.pop()
        if k not in seen:
            seen.add(k)
            roots.extend(refs[k])
    need(len(seen)==len(digests),'unreachable expression fragments')
    return keyed(values)

def lines(rows):
    return ''.join('\t'.join((n,*v))+'\n' for n,v in rows.items())

def verify_signatures(current,expected):
    need(list(current)==list(expected),'declaration order or presence')
    for n,c in current.items():
        e=expected[n]
        need(c[:2]==e[:2],'module or class')
        need(c[2:4]==e[2:4],'binder status')
        need(c[4]==e[4],'type fingerprint')
        need(c[5]==e[5],'definition fingerprint')

def axioms(graph):
    need({n for n,(_,k) in graph.items() if k=='axiom'}==AXIOMS,'axiom set')

def verify_membership(spec,first,second):
    axioms(first)
    axioms(second)
    need(all(first[k]==second[k] for k in first.keys() & second.keys()),'shared owner')
    for n,(k,m,r,_) in spec.items():
        need((n in first)==(r in {'primary','core'}),'primary dispatch')
        need(n in first or n in second,'missing supplementary declaration')
        need(first.get(n,second.get(n))==(m,k),'owner mismatch')
    return {**first,**second}

def controls(spec,first,second,expected):
    results=[]
    def reject(title,reason,test):
        try:test()
        except ValueError as exc:
            need(str(exc)==reason,'incorrect rejection of '+title)
            results.append([title,reason])
        else:raise ValueError('admitted alteration of '+title)
    reject('missing earlier minimum','missing supplementary declaration',
           lambda:verify_membership(spec,first,{k:v for k,v in second.items() if k!=MINIMUM}))
    reject('missing fresh theorem','primary dispatch',
           lambda:verify_membership(spec,{k:v for k,v in first.items() if k!=FOCUS},second))
    reject('extra axiom','axiom set',lambda:verify_membership(spec,first,{**second,'unapproved':('Probe','axiom')}))
    reject('swapped prior and current answer definitions','definition fingerprint',
           lambda:verify_signatures({**expected,VALUE:(*expected[VALUE][:5],expected[PREVIOUS_VALUE][5])},expected))
    reject('weaker limit claim','type fingerprint',
           lambda:verify_signatures({**expected,FOCUS:(*expected[FOCUS][:4],expected[QUESTION][4],'-')},expected))
    reject('lost hypothesis in the 327-term reading','binder status',
           lambda:verify_signatures({**expected,READ:(*expected[READ][:2],'other',*expected[READ][3:])},expected))
    reject('unrelated theorem with same label','module or class',
           lambda:verify_signatures({**expected,MINIMUM:('thm','Ruler170.Limit',*expected[MINIMUM][2:])},expected))
    return results

def verify_capture(work,spec):
    first=keyed(paths(work/'core.tsv'))
    second=keyed(paths(work/'extra.tsv'))
    union=verify_membership(spec,first,second)
    need(sha(work/'core.tsv')==CORE and sha(work/'extra.tsv')==EXTRA,'closure fingerprints')
    need(len(first)==118289 and len(second)==67271 and len(union)==120180,'closure census')
    expected=keyed(paths(HERE/'signatures.tsv'))
    need(sha(HERE/'signatures.tsv')==SIGNATURES,'reviewed signatures')
    current=fingerprints(work)
    verify_signatures(current,expected)
    need(list(expected)==list(spec),'signature targets')
    for n,(k,m,_,_) in spec.items():
        need(current[n][:2]==(k,m),'target module and class')
    for k,n in paths(HERE/'primary.tsv'):
        if k=='closed':
            need(current[n][2:4]==('other','0'),'unexpected parameters')
    (work/'checked-signatures.tsv').write_text(lines(current),encoding='utf-8')
    probes=[n for n,(k,m,r,h) in spec.items() if k=='thm' and r=='additional']
    rows=(work/'capture.txt').read_text(encoding='utf-8').splitlines()
    need(rows[:3]==['STATEMENTS 911 32292','GRAPH 170 118289 4539501','GRAPH 195 67271 2586693'],
         'graph transcript')
    membership=[f'MEMBER {n} {str(n in first).lower()} {str(n in second).lower()}' for n in spec]
    suffixes=['exact copy accepted','altered type rejected declTypeMismatch','altered proof rejected declTypeMismatch']
    outputs=[f'CONTROL {n} {s}' for n in probes for s in suffixes]
    need(len(probes)==137 and rows[3:]==membership+outputs+['INVENTORY PASS 911 170 195 137'],
         'probe transcript')
    return dict(catalogue=len(current),previous=682,primary_roots=170,supplementary_roots=195,
                primary_closure=len(first),supplementary_closure=len(second),union=len(union),
                shared=len(first)+len(second)-len(union),axioms=sorted(AXIOMS),kernel_acceptances=len(probes),
                kernel_rejections=2*len(probes),checked_signatures_sha256=SIGNATURES,
                inventory_rejections=controls(spec,first,second,expected))
