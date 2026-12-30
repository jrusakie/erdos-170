"""Private negative fixtures. No fixture path is a dependency of any proof or exporter."""
from control import *
NEG=B/'negative'
def emit(f,s):
    if not f.exists():
        f.parent.mkdir(parents=True,exist_ok=True)
        with f.open('x') as out:out.write(s)
    same(s,f.read_text(),str(f))
def prepare():
    src=P/'Ruler170/FocusQuestion.lean'
    same(sha(src),PLAN['sources'][QUESTION]['source'],'Question fixture')
    full=src.read_text()
    head=full[:full.index('/-- The problem is to determine the limit')]
    typ=full.split('lemma erdos170 : ',1)[1].split(' := by',1)[0]
    value=full.split('lemma erdos170 : ',1)[1].split(' := by',1)[1].split('theorem value_slot',1)[0].strip('\n')
    need('exact Erdos170.erdos170.restricted_limit' in value,'proof boundary')
    same(typ,'Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer)','exact target')
    positive='lemma erdos170 : '+typ+' := by\n'+value+'\n'
    for k,data in {
      'original':positive,
      'removed':'',
      'weaker':'lemma erdos170 : False → '+typ+' := by\n  intro _\n'+value+'\n',
      'openHole':'lemma erdos170 : '+typ+' := by sorry\n',
      'extraAxiom':'axiom negativeShortcut : '+typ+'\nlemma erdos170 : '+typ+' := negativeShortcut\n',
    }.items():
        body=head+data
        if k!='removed':body+='\nexample : '+typ+' := @Ruler170.Question.erdos170\n'
        body+='end Ruler170.Question\n#print axioms Ruler170.Question.erdos170\n'
        emit(NEG/k/'Challenge.lean',body)
    # Same two hypothesis probes and falsified kernel input as the historical controls.
    base=(A/'verify.sh').read_text()
    for name in ('Width','MissingBlock'):
        marker='cat >"$dir/'+name+'.lean" <<\'LEAN\'\n'
        need(base.count(marker)==1,name)
        emit(NEG/(name+'.lean'),base.split(marker,1)[1].split('\nLEAN\n',1)[0]+'\n')
    emit(NEG/'kernel/Planted.lean','set_option debug.skipKernelTC true in\ntheorem planted : (0 : Nat) = 1 := by decide +kernel\n')
    emit(NEG/'kernel/Sound.lean','theorem soundControl : (0 : Nat) = 0 := rfl\n')
    manifest={str(f.relative_to(NEG)):sha(f) for f in NEG.rglob('*.lean')}
    emit(NEG/'fixtures.json',json.dumps(manifest,sort_keys=True,indent=2)+'\n')
    print('Negative fixtures',len(manifest))
def fixture(tag,k):
    folder=NEG/k
    d=NEG if k.endswith('.lean') else folder
    f=k if k.endswith('.lean') else 'Challenge.lean'
    same(sha(d/f),get(NEG/'fixtures.json')[str((d/f).relative_to(NEG))],'fixture')
    if k=='MissingBlock.lean':
        same((d/'MissingBlock-public.lean').read_bytes(),b'module\n'+(d/f).read_bytes(),'same failing proof')
        f='MissingBlock-public.lean'
    bad=k in ('removed','weaker','Width.lean','MissingBlock.lean')
    checked(tag,[BIN/'lean','-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false',f],cwd=d,expect=int(bad))
    s=readlog(tag)
    if bad:
        need(('error:' in s if k!='removed' else 'error(lean.unknownIdentifier):' in s) and 'PANIC' not in s and 'sorryAx' not in s,'wrong rejection')
        if k=='removed':
            need(s.strip()=="Challenge.lean:69:14: error(lean.unknownIdentifier): Unknown constant `Ruler170.Question.erdos170`",k)
        else:
            needle={'weaker':'False →','Width.lean':'1 - 2 * b < 2 * a ^ 2 → SparseRulers.Feasible (Ruler170.Profile.measure a h)',
                 'MissingBlock.lean':'Ruler170.Borel.BlockTests →'}[k]
            need('mismatch' in s.lower() and needle in s,('wrong diagnostic',k))
        return
    if k=='original':
        clean_text(s,k)
        ax=printed_axioms(s)
        need(len(ax)==1 and ax[0][0]=='Ruler170.Question.erdos170' and set(ax[0][1])==STANDARD,k)
    else:
        needle={'openHole':'sorryAx','extraAxiom':'Ruler170.Question.negativeShortcut'}[k]
        need(needle in s and 'error:' not in s and 'depends on axioms:' in s,k)
        try:printed_axioms(s)
        except RuntimeError as err:
            need('axioms' in str(err) and needle in str(err),('wrong audit rejection',str(err)))
        else:raise RuntimeError('unexpected acceptance '+k)
def checker_fixture(token,n,stage):
    # The only olean ever used here comes from the two small local test fixtures.
    folder=NEG/'kernel'
    target=folder/'out'
    target.mkdir(exist_ok=True)
    tag='negative/'+token+'-'+n+'-'+stage
    same(sha(folder/(n+'.lean')),get(NEG/'fixtures.json')['kernel/'+n+'.lean'],n)
    path=[target]
    if stage=='compile':
        need(not (target/(n+'.olean')).exists(),'fresh control object')
        cmd=[BIN/'lean','-j1','-DElab.async=false','-o','out/'+n+'.olean',n+'.lean']
    else:
        need((target/(n+'.olean')).is_file() and stage in ('ordinary','fresh'),'fixture')
        cmd=[BIN/'leanchecker','-v',*(['--fresh'] if stage=='fresh' else []),n]
    bad=n=='Planted' and stage!='compile'
    try:run(tag,cmd,path,cwd=folder,seconds=300 if stage!='compile' else 90,rss=4*G)
    except RuntimeError:
        if not bad:raise
    rr=verify_receipt(tag,int(bad))
    same(rr['environment'],env(path),'isolated checker')
    s=readlog(tag);e=log(tag,'err').read_text()
    if stage!='compile':
        need('replaying '+n+(' with --fresh' if stage=='fresh' else '') in s,'official attempt absent')
    if bad:need("while replaying declaration 'planted" in s+e,'wrong negative kernel error')
    else:clean_text(s+e,tag)
    print(tag,rr['exit'],rr['peak'],rr['elapsed'],flush=True)
def reject(label,f,pattern):
    try:f()
    except RuntimeError as e:
        need(pattern in str(e),('unexpected issue',label,e))
        print('EXPECTED',label,pattern,flush=True)
    else:raise RuntimeError(('negative control accepted',label))
def receipts():
    name='Ruler170.Profile'
    path=P/rel(name).with_suffix('.lean')
    h=PLAN['sources'][name]['source']
    same(h,sha(path),'unchanged')
    wrong=('1' if h[0]=='0' else '0')+h[1:]
    reject('tampered source digest',lambda:same(wrong,sha(path),name),name)
    case='build/Ruler170.FastSigns'
    r=verify_receipt(case);logdata=log(case).read_bytes()
    need(len(logdata)>20,'positive output')
    same(r['stdout_sha'],hashlib.sha256(logdata).hexdigest(),'original log')
    for key,body in [('empty',b''),('truncated',logdata[:-5])]:
        reject(key+' log',lambda:same(r['stdout_sha'],hashlib.sha256(body).hexdigest(),'bad output'), 'bad output')
if __name__=='__main__':
    token,*tasks=sys.argv[1:]
    if token=='prepare':prepare();sys.exit()
    lock=batchlock()
    prerequisite()
    for k in tasks:
        if k=='receipts':receipts()
        elif k in ('compile','ordinary','fresh'):
            for n in ('Sound','Planted'):checker_fixture(token,n,k)
        else:fixture('negative/'+token+'-'+k,k)
        put(E/('neg-'+token+'-'+k+'.json'),dict(test=k,when=utc(),code=sha(__file__),common=sha(B/'control.py'),fixture=sha(NEG/'fixtures.json'),build=sha(E/'built.json')))
        print('PASS',k,flush=True)
