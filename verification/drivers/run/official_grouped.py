"""Standard unmodified LeanChecker. One explicit module argument per command, no concurrency."""
from resolution import ROOTS_WITH_CHILDREN,QUOTED,argof,view,inventory
from control import *
from official import ordered_modules as earlier_order
EARLY=list(earlier_order())[:41]
PREVIOUS=171
OLDLOG='a576f55bdc76473e6cbd340fc1777e95f4d49c65450dcb02a709f015d7e591eb'
def ordered_modules():
    order=EARLY+QUOTED+ROOTS_WITH_CHILDREN
    fixed=set(order)
    order+=[n for n in PLAN['order'] if n not in fixed]
    same(Counter(order),Counter(PLAN['order']),'singleton coverage')
    imports_all={}
    for n in PLAN['order']:
        d=PLAN['sources'][n]
        imports_all[n]='Mathlib' in d['imports'] or any(imports_all[m] for m in d['own'])
    # Stable partition of remaining singleton checks according to shared imports.
    light=[n for n in order[PREVIOUS:] if not imports_all[n]]
    heavy=[n for n in order[PREVIOUS:] if imports_all[n]]
    same([len(light),len(heavy)],[1227,1346],'number of remaining checks')
    order=order[:PREVIOUS]+light+heavy
    same(Counter(order),Counter(PLAN['order']),'no omissions')
    return {n:[n] for n in order}
def confirm_resolution(full=False):
    a=E/'resolution-pass.json';r=get(a)
    for k,f in [('verifier',B/'companion/CheckResolution.lean'),('driver',B/'resolution.py'),('modules',E/'resolution.tsv'),('ledger',E/'compiled.ndjson'),('build',E/'built.json'),('tool',BIN/'leanchecker')]:
        same(r[k],sha(f),('selection proof',k))
    need(sha(B/'official.py')=='006f905738b1aa85273c1f6efc9bcacebfedaacb537fdee24b296a2de8d459cb','first driver')
    inv=(E/'resolution.tsv').read_text()
    if full:same(inventory(),inv,'all files at close')
    same(set(r['trials']),{QUOTED[0],*ROOTS_WITH_CHILDREN},'critical views')
    for n,v in r['trials'].items():
        same(v['selection'],[n],'singleton')
        same(v['paths'],list(map(str,view(n))),'view')
        same(v['count'],len(inv.splitlines()),'all')
        rr=verify_receipt(v['tag'])
        same(v['sha'],sha(log(v['tag'],'json')),'selection receipt')
        same(rr['environment'],env(view(n)),'env receipt')
        same(unquote(readlog(v['tag'])).splitlines()[-3:],['RESOLVED\t'+str(v['count']),'SELECT\t'+n,'SINGLE\t'+n],'selection result')
    return sha(a)
def checker_command(module,fresh):
    need(module in PLAN['sources'],'not a proof module')
    return [BIN/'leanchecker','-v',*(['--fresh'] if fresh else []),argof(module)]
def inspect(tag,n,fresh,expect):
    t=verify_receipt(tag)
    same(list(map(str,checker_command(n,fresh))),t['argv'][5:],'official command')
    same(str(P),t['cwd'],'isolated cwd')
    same(env(PATHS if fresh else view(n)),t['environment'],'effective environment')
    s=readlog(tag)
    clean_text(s+log(tag,'err').read_text(),tag)
    lines=s.strip().splitlines()
    if not fresh:
        same(s,'replaying '+argof(n)+'\n','literal ordinary output')
    if fresh:
        same(['replaying '+n+' with --fresh'],lines,'fresh completion')
    else:
        same(sorted('replaying '+m for m in expect),sorted(map(unquote,lines)),'replayed modules')
    return t
def received(fresh=False):
    f=E/('fresh.ndjson' if fresh else 'ordinary.ndjson')
    if not f.exists():return {}
    records={}
    need(sha(B/'official_single.py')=='8ebacb678838789856b80f7229bba407a295805b5c5b3cdd80e44d38dd584c9e','single driver')
    if not fresh:
        prefix=b''.join(f.read_bytes().splitlines(keepends=True)[:PREVIOUS])
        same(hashlib.sha256(prefix).hexdigest(),OLDLOG,'first records')
    ords=ordered_modules()
    for line in f.read_text().splitlines():
        c=json.loads(line);n=c['n'];tag=c['tag']
        need(n not in records,('duplicate',n))
        same(c['sha'],sha(log(tag,'json')),tag)
        same(c['build'],sha(E/'built.json'),tag)
        inspect(tag,n,fresh,[n] if fresh else ords[n])
        same(c['footprint'],footprint(tag),'charged memory')
        same(c['replayed'],[n] if fresh else ords[n],'coverage')
        expected=__file__
        if not fresh and len(records)<PREVIOUS:
            expected=B/('official.py' if n in EARLY else 'official_single.py')
        same(c['driver'],sha(expected),'official driver')
        same(get(log(tag,'json'))['supervisor'],sha(B/'guard.py'),'monitor')
        if not fresh and n in ROOTS_WITH_CHILDREN:same(c['selection'],sha(E/'resolution-pass.json'),'single selection')
        records[n]=c
    return records
def footprint(tag):
    data=re.findall(r'(\d+)\s+peak memory footprint',log(tag,'err').read_text())
    need(len(data)==1 and int(data[0])>0,('footprint',tag))
    return int(data[0])
def checkone(key,n,expect,fresh,base):
    stem='fresh' if fresh else 'ordinary'
    tag=stem+'/'+n+'.'+key
    cmd=checker_command(n,fresh)
    need((OUT/rel(n).with_suffix('.olean')).is_file(),n)
    cpu_s=43200 if fresh else 900
    mem=16*G if fresh else 8*G
    if not fresh and n in ROOTS_WITH_CHILDREN:
        confirm_resolution()
        run(tag,cmd,view(n),seconds=cpu_s,rss=mem,base=base,period=.75)
    else:
        checked(tag,cmd,seconds=cpu_s,rss=mem,base=base,period=1.5 if fresh else .75)
    r=inspect(tag,n,fresh,expect)
    x=dict(n=n,tag=tag,footprint=footprint(tag),driver=sha(__file__),selection=sha(E/'resolution-pass.json') if n in ROOTS_WITH_CHILDREN and not fresh else None,sha=sha(log(tag,'json')),build=sha(E/'built.json'),elapsed=r['elapsed'],peak=r['peak'],end=r['end']['utc'],replayed=expect)
    note(E/(stem+'.ndjson'),x)
    return x
def do_ordinary(key,limit):
    ords=ordered_modules()
    prior=received()
    same(list(prior),list(ords)[:len(prior)],'chronology')
    base=host(True);completed=0
    print('Ordinary',len(prior),'of',len(ords),'invocations previously passed here',flush=True)
    for n,targets in ords.items():
        if n in prior:continue
        prior[n]=checkone(key,n,targets,False,base);completed+=1
        if limit and completed>=limit:break
    coverage=Counter(m for x in prior.values() for m in x['replayed'])
    if len(prior)==len(ords):
        same(Counter(PLAN['order']),coverage,'ordinary coverage')
        put(E/'ordinary-pass.json',dict(utc=utc(),selection=confirm_resolution(True),invocations=len(ords),modules=len(coverage),ledger=sha(E/'ordinary.ndjson'),
            proof=sha(E/'built.json'),elapsed=sum(x['elapsed'] for x in prior.values()),rss=max(x['peak'] for x in prior.values()),footprint=max(x['footprint'] for x in prior.values())))
    print('ORDINARY RECEIPTS',len(prior),'covered',len(coverage),'of',len(PLAN['order']),flush=True)
def do_fresh(key,n):
    need(n in {ROOT,QUESTION,'Ruler170.FocusDetermination','Ruler170.FastSigns','Ruler170.WeightRule'},'fresh target')
    same(get(E/'ordinary-pass.json')['ledger'],sha(E/'ordinary.ndjson'),'ordinary prerequisite')
    prior=received(True)
    need(n not in prior,'already replayed')
    rec=checkone(key,n,[n],True,host(True))
    print('OFFICIAL FRESH PASS',n,rec['elapsed'],rec['peak'],flush=True)
if __name__=='__main__':
    mode,key,arg=sys.argv[1:]
    lock=batchlock()
    prerequisite()
    confirm_resolution()
    for gate in ('verify','headers','axioms'):
        need(any(get(f)['ledger']==sha(E/'compiled.ndjson') for f in (E/'gates').glob('*-'+gate+'.pass.json')),('missing gate',gate))
    if mode=='ordinary':do_ordinary(key,int(arg))
    elif mode=='fresh':do_fresh(key,arg)
    else:raise ValueError(mode)
