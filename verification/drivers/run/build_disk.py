"""One chronological build. Resume only from identity-checked receipts inside this clean tree."""
from guard import *
import fcntl
def space(paths):
    rows=query(['/usr/bin/du','-sk',*map(str,paths)]).splitlines()
    need(len(rows)==len(paths),('du',paths))
    return sum(int(line.split()[0])*1024 for line in rows)
def storage(token, static, i):
    # The immutable packages, including both names for the APFS clones,
    # are charged up front. Count the entire mutable tree at each checkpoint.
    charge=static+space([f for f in B.iterdir() if f.name not in ('unpack','vendor')])
    note(E/'disk.ndjson',dict(utc=utc(),token=token,next_module=i,fixed=static,charged=charge,free=shutil.disk_usage(B).free))
    need(charge<=18*G,('workspace quota',charge))
def main(token):
    lock=(B/'building.lock').open('a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    base=host(True)
    need(not safe(base,base),('pressure',base))
    static=space([B/'vendor',B/'unpack'])
    clean=get(E/'clean.json');plan=get(E/'plan.json')
    need(get(E/'vendor.json')['input_manifest']==clean['main'],'external lock')
    need(len(plan['order'])==2744 and not any((B/'vendor').glob('FormalConjectures*')),'invalid scope')
    need(not safe(base,clean['host']) or token!='01','initial resource checks')
    if (E/'start-01.json').exists():
        for f,h in get(E/'start-01.json')['inputs'].items():need(sha(B/f)==h,('unstable inputs',f))
    need(all(sha(BIN/n)==v for n,v in clean['tools'].items()),'tools changed')
    need(sha(S/'focus_manifest.json')==clean['main'] and sha(S/'route/wsave1.snapshot.json')==clean['weights'],'lock changed')
    paths=[OUT,T/'lib/lean',B/'vendor']
    check=sp.check_output([BIN/'lake','env','/usr/bin/printenv','LEAN_PATH'],cwd=P,env=env([B/'vendor']),text=True).strip()
    need(check==env(paths)['LEAN_PATH'] and all(p.resolve()==p for p in paths),('path',check))
    done=[json.loads(line) for line in (E/'compiled.ndjson').read_text().splitlines()]
    names=[item['name'] for item in done]
    need(names==plan['order'][:len(done)] and names[0]=='Ruler170.FocusCode','chronology')
    expected=set()
    for item in done:
        n=item['name']
        need(parts(n)==item['outputs'] and item['src']==plan['sources'][n]['source'] and
            sha(P/rel(n).with_suffix('.lean'))==item['src'] and
            sha(E/(item['tag']+'.json'))==item['receipt'],('unstable',n))
        expected.update(OUT/rel(n).parent/k for k in item['outputs'])
    need({f for f in OUT.rglob('*') if f.is_file()}==expected,'unexpected output')
    need(not any(f.is_symlink() for f in P.rglob('*')),'symlink')
    files=[B/'build_disk.py',E/'plan.json',E/'vendor.json',P/'lakefile.toml',P/'lean-toolchain',P/'lake-manifest.json',B/'guard.py',B/'build.py',B/'stage.py',B/'pilot.py',B/'cache.py',B/'launch.py',E/'cache.json',E/'ltars.json',E/'clean.json',E/'dependencies.lock.json']
    put(E/('start-'+token+'.json'),dict(host=base,prefix=len(done),env=env(paths),inputs={str(f.relative_to(B)):sha(f) for f in files}))
    print(utc(),'START',len(names),'/',len(plan['order']),check,flush=True)
    storage(token, static, len(names)+1)
    ready=set(names)
    for i,n in enumerate(plan['order'][len(done):],len(done)+1):
        record=plan['sources'][n]
        need(all(c in ready for c in record['own']),('missing predecessor',n))
        need(sha(record['origin'])==record['source'],('source changed',n))
        if i%20==0 or i<4:
            h=host(True);print('MILESTONE',i,h,flush=True)
            need(not safe(h,base),('resource guard',h))
            if i!=len(done)+1:storage(token, static, i)
        tag='build/'+n
        if (E/(tag+'.json')).exists():tag+='.'+token
        compile_one(n,record['source'],paths,tag,base)
        ready.add(n)
    storage(token, static, None)
    put(E/'built.json',dict(host=host(True),prefix=len(done),compiled=len(ready),ledger=sha(E/'compiled.ndjson'),plan=sha(E/'plan.json')))
if __name__=='__main__':main(*sys.argv[1:])
