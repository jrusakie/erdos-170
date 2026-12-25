"""Materialize pinned Lake dependencies in an isolated project. No history or updates."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, shutil, ctypes
def copy_cache(source,dest):
    if source.is_symlink() or dest.exists():sys.exit('invalid cache location')
    dest.parent.mkdir(parents=True,exist_ok=True)
    if sys.platform=='darwin':
        cf=ctypes.CDLL(None,use_errno=True).clonefile
        cf.argtypes=(ctypes.c_char_p,ctypes.c_char_p,ctypes.c_uint)
        cf.restype=ctypes.c_int
        if not cf(os.fsencode(source),os.fsencode(dest),0):return
        if dest.exists():sys.exit('partial copy')
    if source.is_dir():shutil.copytree(source,dest,symlinks=True)
    else:shutil.copy2(source,dest)

donor=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else None
p = Path(sys.argv[1]).resolve(strict=True)
blob = (p / 'lake-manifest.json').read_bytes()
if hashlib.sha256(blob).hexdigest()!='8bfc8cf0ccf27b240336e679a79e5e3105b58eee466f9d73cc5a87699e5e1ea0':
    sys.exit('unexpected source manifest')
env = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM='1', GIT_TERMINAL_PROMPT='0',
    GIT_OPTIONAL_LOCKS='0',GIT_CONFIG_COUNT='2',GIT_CONFIG_KEY_0='pack.threads',
    GIT_CONFIG_VALUE_0='1',GIT_CONFIG_KEY_1='pack.windowMemory',GIT_CONFIG_VALUE_1='64m')
def git(*args):
    return subprocess.run(['git', '-C', folder, '-c', 'gc.auto=0', '-c', 'core.hooksPath='+os.devnull, *args], env=env, check=True, stdout=subprocess.PIPE, text=True, timeout=180).stdout.strip()
for dep in json.loads(blob)['packages']:
    name, rev, url = (dep[k] for k in ('name','rev','url'))
    folder = p / '.lake/packages' / name
    folder.mkdir(exist_ok=True,parents=True)
    if folder.resolve() != folder:
        sys.exit('package link not allowed')
    if not (folder / '.git').exists():
        git('init','-q')
        git('remote','add','origin',url)
    if git('remote','get-url','origin') != url or (folder / '.git').is_symlink():
        sys.exit('unexpected package location')
    upstream='origin'
    if donor:
        mirror=donor/name
        if mirror.resolve()!=mirror or not (mirror/'.git').is_dir():sys.exit('not a snapshot: '+name)
        if git('-C',mirror,'rev-parse','HEAD')!=rev:sys.exit('wrong donor HEAD: '+name)
        upstream=mirror
    if (folder / '.git/HEAD').read_text().strip() != rev:
        git('fetch','-q','--no-tags','--depth=1','--update-shallow',upstream,rev)
        git('checkout','-q','--detach',rev)
    if git('rev-parse','HEAD') != rev or git('status','--porcelain','--untracked-files=no'):
        sys.exit('revision or working tree mismatch: '+name)
    if donor and not (folder/'.lake/build').exists():
        # Copy dependency outputs only. Never copy a solved problem or repository settings.
        if name=='formal_conjectures':
            ld=Path('.lake/build/lib/lean')
            for n in ('FormalConjecturesUtil','FormalConjecturesForMathlib'):
                for src in sorted((mirror/ld).glob(n+'*')):
                    if src.name==n or src.name.startswith(n+'.'):
                        copy_cache(src,folder/ld/src.name)
        else:
            for n in ('build','ProofWidgets4.tar.gz','ProofWidgets4.tar.gz.trace'):
                src=mirror/'.lake'/n
                if src.exists():copy_cache(src,folder/'.lake'/n)
    print(name,rev,flush=True)
