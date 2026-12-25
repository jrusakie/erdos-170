"""Reproduce the external checker tools from two pinned projects.

An optional directory containing git clones may replace network access.
Only the exporter is backported. The checker sources stay unmodified.
"""
from pathlib import Path
import hashlib,subprocess,sys,tarfile,io,os

pins={'nanoda_lib':('ammkrn/nanoda_lib','7aa17cf6d5aca6a298db935f5a317076db2d1e25'),
      'lean4export':('leanprover/lean4export','076e8e57707e813375e8f9da8bf989799ace9680')}
def run(*a):
    return subprocess.check_output(a,env=dict(os.environ,GIT_CONFIG_GLOBAL=os.devnull,
            GIT_CONFIG_NOSYSTEM='1',GIT_OPTIONAL_LOCKS='0',GIT_TERMINAL_PROMPT='0'))
def install(folder,mirror=None):
    folder=folder.resolve()
    folder.mkdir(parents=True,exist_ok=True)
    for name,(repo,rev) in pins.items():
        dest=folder/name
        if dest.exists(): sys.exit('existing tool directory '+str(dest))
        if mirror:
            src=Path(mirror).resolve()/name
        else:
            src=folder/('src-'+name)
            src.mkdir()
            run('git','-C',src,'init','-q')
            run('git','-C',src,'-c','gc.auto=0','fetch','--no-tags','--depth=1',
                'https://github.com/'+repo+'.git',rev)
        def git(*args):
            return run('git','-C',src,'--no-replace-objects',*args)
        if git('rev-parse',rev+'^{commit}').decode().strip()!=rev:
            sys.exit('missing commit '+rev)
        snapshot=git('archive','--format=tar',rev)
        dest.mkdir()
        with tarfile.open(fileobj=io.BytesIO(snapshot),mode='r:') as tar:
            for m in tar:
                if not (m.isfile() or m.isdir()) or not (dest/m.name).resolve().is_relative_to(dest):
                    sys.exit('unsafe git archive')
                if m.isfile():
                    p=dest/m.name
                    p.parent.mkdir(parents=True,exist_ok=True)
                    p.write_bytes(tar.extractfile(m).read())
        print('PIN',repo,rev,'TREE',git('rev-parse',rev+'^{tree}').decode().strip())
    p=folder/'lean4export'
    (p/'lean-toolchain').write_text('leanprover/lean4:v4.24.0\n')
    f=p/'Export.lean'
    s=f.read_text(encoding="utf-8")
    if s.count('String.ofList')!=1: sys.exit('unexpected String API')
    s=s.replace('String.ofList','String.mk')
    if s.count('recursorNames.union names')!=1: sys.exit('unexpected union API')
    s=s.replace('recursorNames.union names','recursorNames ++ names')
    f.write_text('-- Backported for Lean 4.24 by checks/prepare_tools.py.\n'+s,encoding='utf-8')
    print('ADAPTED Export.lean',hashlib.sha256(f.read_bytes()).hexdigest())

if __name__=='__main__':
    install(Path(sys.argv[1]), *sys.argv[2:])
