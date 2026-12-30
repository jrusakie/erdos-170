"""One fixed-commit FC file with a #guard_msgs for the rendering of lambdas."""
from guard import *
import fcntl,tomllib
name='FormalConjecturesForMathlib.Computability.TuringMachine.Notation'
fc=A/'.lake/packages/formal_conjectures'
config=fc/'lakefile.toml'
lock=(B/'building.lock').open('a')
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
plan=get(E/'plan.json')
need(query(['/usr/bin/git','-C',str(fc),'rev-parse','HEAD:lakefile.toml'])==query(['/usr/bin/git','-C',str(fc),'hash-object','--no-filters','lakefile.toml']),'dependency settings')
need(tomllib.loads(config.read_text())['leanOptions']['pp']['unicode']['fun'] is True,'pinned pp flag')
for f,h in get(E/'start-01.json')['inputs'].items():need(sha(B/f)==h,('input',f))
done=[json.loads(line) for line in (E/'compiled.ndjson').read_text().splitlines()]
need([r['name'] for r in done]+[name]==plan['order'][:len(done)+1],'chronology')
for row in done:
    need(parts(row['name'])==row['outputs'] and sha(E/(row['tag']+'.json'))==row['receipt'],'prefix')
need(not parts(name) and not any(q.is_symlink() for q in P.rglob('*')),'out')
f=rel(name).with_suffix('.lean')
o=OUT/rel(name).with_suffix('.olean')
paths=[OUT,T/'lib/lean',B/'vendor']
need(sha(P/f)==sha(fc/f)==plan['sources'][name]['source'],'module')
need(env(paths)['LEAN_PATH']==sp.check_output([BIN/'lake','env','/usr/bin/printenv','LEAN_PATH'],cwd=P,env=env([B/'vendor']),text=True).strip(),'search')
need(not safe(host(True),get(E/'start-01.json')['host']),'host')
tag='build/'+name+'.unicode'
flag='-Dpp.unicode.fun=true'
put(E/'notation-flag.json',dict(utc=utc(),name=name,file=str(config),digest=sha(config),driver=sha(__file__),flag=flag,source=sha(P/f),before=sha(E/'compiled.ndjson')))
r=run(tag,[BIN/'lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',flag,'-o',o.relative_to(P),f],paths)
s=(E/(tag+'.log')).read_text()
need(not any(k in s for k in ('error:','warning:','sorry','PANIC')) and o.is_file() and sha(P/f)==sha(fc/f),'guard messages')
item=dict(name=name,src=sha(P/f),outputs=parts(name),tag=tag,receipt=sha(E/(tag+'.json')),elapsed=r['elapsed'],rss=r['peak'],end=r['end']['utc'])
note(E/'compiled.ndjson',item)
print('BUILT',name,r['elapsed'],r['peak'])
