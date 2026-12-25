"""Copy only the C output pairs of the pinned utilities for Lake's cache check."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys
pin='5f2098d5aa4410777edbbc2d49b5b8671eec7835'
def git(d,*cmd):
    return subprocess.check_output(['git','--no-optional-locks','-C',d,*cmd],
        env=dict(os.environ,GIT_CONFIG_GLOBAL=os.devnull,GIT_CONFIG_NOSYSTEM='1'),text=True).strip()
def need(x,reason):
    if not x: raise ValueError(reason)
def run(project,donor):
    source=donor.resolve(strict=True)
    dest=project.resolve(strict=True)/'.lake/packages/formal_conjectures'
    need(source!=dest,'same source and destination')
    for d in [source,dest]:
        need(git(d,'rev-parse','HEAD')==pin and not git(d,'status','--porcelain','--untracked-files=no'),
             'different pin or modified checkout')
    b=Path('.lake/build')
    ld=b/'lib/lean'
    pairs=[]
    for p in (dest/ld).rglob('*.trace'):
        name=p.relative_to(dest/ld).with_suffix('')
        if name.parts[0] not in ('FormalConjecturesUtil','FormalConjecturesForMathlib'):continue
        old=source/ld/name.with_suffix('.trace')
        need(old.is_file() and old.read_bytes()==p.read_bytes(),'different trace '+str(name))
        c=b/'ir'/name.with_suffix('.c')
        h=c.with_suffix('.c.hash')
        need((source/h).read_text().strip()+'.c'==json.loads(p.read_bytes())['outputs']['c'],
             'wrong C artifact id '+str(name))
        for rel in (c,h):
            f=source/rel
            need(f.is_file() and f.resolve()==f,'invalid donor file')
            pairs.append((f,dest/rel))
    need(len(pairs)>0,'missing utility C pairs')
    for old,new in pairs:
        new.parent.mkdir(exist_ok=True,parents=True)
        if not new.exists():shutil.copyfile(old,new)
        need(new.read_bytes()==old.read_bytes(),'changed copy')
    print('UTILITY C PAIRS',len(pairs)//2,'PIN',pin,'PASS')
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
