"""Rebuild the independent checker from a pinned, hashed source tree."""
import argparse, hashlib, json, os, shutil, subprocess as sp
from pathlib import Path
from datetime import datetime, timezone

ORIGIN='https://github.com/ammkrn/nanoda_lib.git'
REVISION='7aa17cf6d5aca6a298db935f5a317076db2d1e25'
SPEC=Path(__file__).resolve().parent/'spec/nanoda-sources.json'
def sha(f):
    with open(f,'rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def need(ok,message):
    if not ok:raise RuntimeError(message)
def read(exe):
    base=exe.parents[2]
    d=json.loads((base/'build-record.json').read_bytes())
    need(d['revision']==REVISION and d['origin']==ORIGIN and d['inventory']==sha(SPEC)
         and d['binary']==sha(exe) and d['driver']==sha(__file__) and
         d['lock']==json.loads(SPEC.read_bytes())['Cargo.lock'] and
         d['log']==sha(base/'build.log'),'unexpected Nanoda provenance')
    return d
def build(src,base,jobs,offline):
    base.mkdir(exist_ok=False)
    if src is None:
        src=base/'upstream'
        sp.run(['git','clone','--no-checkout',ORIGIN,src],check=True)
    env={k:os.environ[k] for k in ('PATH','CARGO_HOME','RUSTUP_HOME','HOME','TMPDIR','SDKROOT') if k in os.environ}
    env.update(GIT_NO_REPLACE_OBJECTS='1',LC_ALL='C',CARGO_TERM_COLOR='never')
    def cmd(*args):return sp.check_output(args,cwd=src,env=env)
    sources=json.loads(SPEC.read_bytes())
    names=set(cmd('git','ls-tree','-r','--name-only','-z',REVISION).decode().split('\0')[:-1])
    need(names==sources.keys(),'different source tree')
    work=base/'sources'
    work.mkdir()
    for name,h in sources.items():
        f=work/name
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(cmd('git','show',REVISION+':'+name))
        need(sha(f)==h,('source hash',name))
    start=datetime.now(timezone.utc).isoformat()
    dest=base/'target'
    flags=['--remap-path-prefix='+str(work)+'=/nanoda/src',
           '--remap-path-prefix='+str(dest)+'=/nanoda/target']
    for name in ('CARGO_HOME','RUSTUP_HOME','HOME'):
        if name in env:flags.append('--remap-path-prefix='+str(Path(env[name]).resolve())+'=/nanoda/'+name.lower())
    # rustc chooses the last matching prefix. Prefer the most specific match.
    flags.sort(key=len)
    env['CARGO_ENCODED_RUSTFLAGS']=chr(31).join(flags)
    args=['cargo','build','--locked','--release','--jobs',str(jobs),'--target-dir',str(dest)]
    if offline:args.append('--offline')
    with (base/'build.log').open('xb') as out:
        sp.run(args,cwd=work,env=env,stdout=out,stderr=sp.STDOUT,check=True)
    for name,h in sources.items():need(sha(work/name)==h,('changed source',name))
    binary=dest/'release/nanoda_bin'
    record=dict(schema=1,origin=ORIGIN,revision=REVISION,inventory=sha(SPEC),driver=sha(__file__),
                lock=sources['Cargo.lock'],cargo=cmd('cargo','--version').decode().strip(),
                rustc=cmd('rustc','--version','--verbose').decode().strip(),binary=sha(binary),
                log=sha(base/'build.log'),started=start,ended=datetime.now(timezone.utc).isoformat(),
                locked=True,release=True,offline=offline,jobs=jobs)
    (base/'build-record.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
    print('Independent kernel',read(binary)['revision'],sha(binary))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=os.cpu_count() or 1)
    p.add_argument('--offline',action='store_true')
    a=p.parse_args()
    build(a.source,a.work.resolve(),a.jobs,a.offline)
