"""Offline consistency check. No Lean compilation or network access."""
from pathlib import Path
import argparse, hashlib, subprocess, sys
import verify
from verify import recover,port,need,base
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def compare(files,edition,count):
    manifest=base/'results'/f'{edition}-assembly.sha256'
    expected={p:h for h,p in (s.split('  ',1) for s in manifest.read_text().splitlines()) if p.endswith('.lean')}
    need(len(expected)==count and set(files)==set(expected),f'bad {edition} source list')
    for p,h in expected.items(): need(h==files[p],f'mismatch {p}')
    print('MATCH',edition,count,'audited Lean sources',flush=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    parser.add_argument('--listings',type=Path)
    args=parser.parse_args()
    root=args.out.resolve()
    need(root!=base and base not in root.parents,'choose an output folder outside this kit')
    root.mkdir(exist_ok=False,parents=True)
    for line in (base/'SHA256SUMS').read_text().splitlines():
        h,p=line.split('  ',1)
        f=base/p
        need(f.resolve().is_relative_to(base) and not f.is_symlink() and sha(f)==h,'bad digest '+p)
    print('DISTRIBUTION PASS',flush=True)
    for cmd in ('direct.py','witness.py'):
        subprocess.run([sys.executable,'-B',base/'checks'/cmd],cwd=base,check=True)
    tree=root/'listings'
    recover.materialize(args.listings or next((base/'upstream').glob('ARR-*.pdf')),tree)
    originals=verify.math_inputs('424',tree)
    compare({'project/'+k:recover.sha(t.encode()) for k,t in originals.items()},'424',55)
    target=root/'solution'
    port.generate(tree,target)
    compare({str(f.relative_to(root)):sha(f) for f in target.rglob('*.lean')},'436',48)
    preview=Path('FormalConjectures/ErdosProblems/170.lean')
    need((base/'preview'/preview).read_bytes()==(target/'src'/preview).read_bytes(),'preview mismatch')
    print('SOURCE CHECK PASS (not kernel replay)',flush=True)
if __name__=='__main__':main()
