"""Check the exact contents of a source snapshot, including the review programs."""
from pathlib import Path
import concurrent.futures, hashlib, os, re, subprocess as sp, sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import edition as ed
ROOT=HERE.parent
SUMS=ROOT/'SHA256SUMS'
HEX=r'[0-9a-f]{64}'
def need(test,label):
    if not test:raise ValueError(label)
def sha(f):
    with open(f,'rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def listed(base):
    for d,dirs,files in os.walk(base):
        if Path(d)==base and '.git' in dirs:dirs.remove('.git')
        for s in dirs+files:
            f=Path(d)/s
            need(not f.is_symlink() and f.exists(),('unexpected link',s))
        for s in files:
            f=Path(d)/s
            if f==SUMS:continue
            key=f.relative_to(base).as_posix()
            need(f.is_file() and all(c not in key for c in '\r\n\\\0'),('unexpected member',key))
            yield key
def index(base):
    keys=sorted(listed(base))
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        return dict(zip(keys,pool.map(sha,(base/k for k in keys))))
def canonical(data):
    return ''.join(f'{v}  {k}\n' for k,v in sorted(data.items())).encode()
def weight_fixture(folder):
    """Ensure the published negative controls come from the positive specification."""
    import json, runpy
    generate=runpy.run_path(str(folder/'python/weights_negative.py'))['changes']
    spec=(folder/'lean/WeightSpec.lean').read_bytes().decode('utf-8')
    altered, locations=generate(spec)
    need(altered.encode('utf-8')==(folder/'lean/WeightAltered.lean').read_bytes(),
         'altered weight control not derived from specification')
    need(len(set(locations))==len(locations)==6 and
         locations==json.loads((folder/'errors.json').read_bytes())['WeightAltered.lean'],
         'weight control line numbers')
def verify(commit=None):
    data=index(ROOT)
    need(SUMS.is_file() and not SUMS.is_symlink() and SUMS.read_bytes()==canonical(data),'checkout differs from SHA256SUMS')
    if commit is not None:
        need(re.fullmatch('[a-f0-9]{40}',commit),'commit syntax')
        def git(*args):
            return sp.check_output(['git','-C',str(ROOT),*args],env={**os.environ,'GIT_NO_REPLACE_OBJECTS':'1'})
        need(git('rev-parse','--verify','HEAD').decode().strip()==commit,'wrong checkout')
        rows=git('ls-tree','-r','-z',commit).split(b'\0')[:-1]
        objects={}
        for row in rows:
            mode,kind,rest=row.split(b' ',2)
            obj,key=rest.split(b'\t',1)
            need(kind==b'blob' and mode in [b'100644',b'100755'],'regular files only')
            objects[key.decode()]=obj.decode()
        need(set(objects)==set(data)|{'SHA256SUMS'},'tree inventory')
        # Hash the bytes used by the verifier, not just the index or the working status.
        for key,digest in objects.items():
            f=ROOT/key
            h=hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0',usedforsecurity=False)
            with f.open('rb') as source:
                for block in iter(lambda:source.read(1<<20),b''):h.update(block)
            need(digest==h.hexdigest(),('Git blob bytes',key))
    p,s,objects=ed.spec()
    need({k.removeprefix('lean/'):v for k,v in data.items() if k.startswith('lean/') and k.endswith('.lean')}==s,'Lean inputs')
    need(p['statement']==data['lean/upstream/170.lean.txt'],'statement source')
    weight_fixture(HERE/'drivers/checks')
    need((ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0','Lean release')
    need(data['checks/candidates/ReadPairs.expected']=='6154e351f7526da7d1956837807e1cd5e69bce837101f52512d8848256f7cafe','evaluated rational inputs')
    # This digest includes the separate review fixtures, even the intentionally
    # invalid test inputs. The mathematical module closure has its own digest.
    lean_inventory={k:v for k,v in data.items() if k.endswith('.lean')}
    need(len(lean_inventory)==2789,'all Lean files, including review inputs')
    need(all(k.startswith(('lean/','review/')) for k in lean_inventory),'Lean file outside audited folders')
    combined=hashlib.sha256(canonical(lean_inventory)).hexdigest()
    return dict(checkout=commit,manifest=sha(SUMS),files=len(data),sources=ed.SOURCES,objects=ed.OBJECTS,
                lean_files=len(lean_inventory),lean_digest=combined,
                statement=p['statement'],lean_commit=ed.LEAN_COMMIT,modules=len(s),artifacts=len(objects))
if __name__=='__main__':
    import json
    info=verify(*sys.argv[1:])
    print('LEAN SOURCES OK',info['lean_files'],info['lean_digest'])
    print(json.dumps(info,sort_keys=True))
