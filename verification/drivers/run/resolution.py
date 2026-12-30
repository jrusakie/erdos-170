"""Prove actual file resolution is invariant under ordinary single-module selection.
No import/export, replay, kernel settings, object manipulation or permanent configuration."""
from control import *
ROOTS_WITH_CHILDREN=['FormalConjecturesForMathlib.Combinatorics.Ramsey',
 'FormalConjecturesForMathlib.Combinatorics.StableMarriage',
 'FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet',
 'FormalConjecturesForMathlib','FormalConjecturesUtil']
QUOTED=['FormalConjecturesForMathlib.Geometry.2d','FormalConjecturesForMathlib.Geometry.3d']
def argof(n):
    if n in QUOTED:return n[:-2]+'«'+n[-2:]+'»'
    return n
def view(n):
    if n not in ROOTS_WITH_CHILDREN:return PATHS
    return [T/'lib/lean',V,OUT/rel(n),OUT]
def roots(d):
    return {f.stem if f.is_file() else f.name for f in d.iterdir() if f.is_dir() or f.suffix=='.olean'}
def inventory():
    names={}
    for i,d in enumerate(PATHS):
        need(all(not roots(d)&roots(a) for a in PATHS[:i]),('root conflict',d))
        for f in sorted(d.rglob('*.olean')):
            path=f.relative_to(d).with_suffix('')
            n='.'.join(path.parts)
            need(n not in names and rel(n)==path and f.is_file() and f.resolve()==f,('inventory',n))
            names[n]=str(f)
    need({k for k,v in names.items() if Path(v).is_relative_to(OUT)}==set(PLAN['order']),'project inventory')
    need(set(ROOTS_WITH_CHILDREN)=={n for n in PLAN['order'] if (OUT/rel(n)).is_dir()},'missing prefix')
    return ''.join(f'{k}\t{v}\n' for k,v in names.items())
def record(label):
    src=B/'companion/CheckResolution.lean'
    inv=E/'resolution.tsv'
    txt=inventory()
    if not inv.exists():
        with inv.open('x') as out:out.write(txt)
    same(inv.read_text(),txt,'inventory changed')
    count=len(txt.splitlines())
    planned=[QUOTED[0],*ROOTS_WITH_CHILDREN]
    trials={}
    for n in planned:
        tag='resolution/'+label+'-'+n
        paths=view(n)
        cmd=[BIN/'lean','-j1','-DElab.async=false','--run',src,inv,argof(n)]
        run(tag,cmd,paths)
        rr=verify_receipt(tag)
        same(rr['environment'],env(paths),'paths')
        same(rr['cwd'],str(P),'isolated project')
        same(rr['argv'][5:],list(map(str,cmd)),'names')
        s=readlog(tag);clean_text(s,tag)
        wanted=['SEARCH\t'+str(path) for path in [*paths,T/'lib/lean']]+['RESOLVED\t'+str(count),'SELECT\t'+n,'SINGLE\t'+n]
        same(unquote(s).splitlines(),wanted,('complete and unique selection',n))
        trials[n]=dict(tag=tag,sha=sha(log(tag,'json')),paths=list(map(str,paths)),count=count,selection=[n])
        print('RESOLUTION PASS',n,count,rr['peak'],round(rr['elapsed'],2),flush=True)
    put(E/'resolution-pass.json',dict(utc=utc(),verifier=sha(src),driver=sha(__file__),modules=sha(inv),
        trials=trials,ledger=sha(E/'compiled.ndjson'),build=sha(E/'built.json'),tool=sha(BIN/'leanchecker')))
if __name__=='__main__':
    lock=batchlock()
    prerequisite()
    record(*sys.argv[1:])
