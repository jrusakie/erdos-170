#!/usr/bin/env python3
"""Build full and reader source archives from a checked edition.
All common paths except the inventory itself must have identical bytes.
"""
from pathlib import Path
import argparse, hashlib, re, sys, zipfile
sys.path.insert(0,str(Path(__file__).resolve().parent))
import source as s, seven
from source import ROOT, SUMS, need, canonical, sha
TITLE='Erdos170-4.1.0'
DATE=(2027,1,2,0,0,0)
def reader(files):
    prefixes=('lean/licenses/','lean/upstream/','lean/tools/','lean/checks/','review/spec/','paper/')
    select={k for k in files if k.startswith(prefixes)}
    select.update({'READER.md','LICENSE','NOTICE','CITATION.cff','constant.py','certificates/requirements.txt',
                   'checks/candidates/hundred.json','checks/candidates/ReadPairs.expected',
                   'checks/candidates/fixed/refaudit/approx.json','lean/NOTICE.md','lean/lean-toolchain',
                   'review/drivers/checks/lean/FocusAudit.lean','review/numerals.py','review/edition.py',
                   'review/seven.py','review/nanoda.py'})
    select.update('checks/'+k+'.py' for k in ('quintic','precision','expansion','regroup','enclosures','literature','reference'))
    select.update({'checks/make_precision.py','checks/compare_precision.py'})
    graph,inputs=seven.checked_inputs()
    select.update('lean/'+k for k in inputs)
    need(select<=files.keys(),('missing reader file',select-files.keys()))
    need(len([f for f in select if f.endswith('.lean')])==len(graph)+1,'reader Lean scope')
    return {k:files[k] for k in sorted(select)}
def eligible(k):
    t=Path(k)
    need(not t.is_absolute() and k==t.as_posix() and not set(t.parts)&{
          '.git','.lake','.DS_Store','__pycache__','.env','node_modules','.venv','target','privado','private'}
          and not re.search(r'\.(?:olean|ilean|pyc|pyo|key|pem)(?:\.|$)',k)
          and '..' not in t.parts and not any(c in k for c in ('\r','\n','\\',':','\0')),'unexpected path '+k)
def write(folder,stem,manifest):
    output=folder/(stem+'.zip')
    sums=canonical(manifest)
    with zipfile.ZipFile(output,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for k in sorted(set(manifest)|{'SHA256SUMS'}):
            eligible(k)
            data=sums if k=='SHA256SUMS' else (ROOT/k).read_bytes()
            if k!='SHA256SUMS':need(hashlib.sha256(data).hexdigest()==manifest[k],'edition changed '+k)
            info=zipfile.ZipInfo(stem+'/'+k,DATE)
            info.create_system=3
            info.external_attr=(0o100755 if k.endswith('.sh') else 0o100644)<<16
            z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)
    with zipfile.ZipFile(output) as z:
        need(z.namelist()==[stem+'/'+k for k in sorted(set(manifest)|{'SHA256SUMS'})],'archive inventory')
        for f in z.infolist():
            k=f.filename[len(stem)+1:]
            need(f.date_time==DATE and f.file_size==(len(sums) if k=='SHA256SUMS' else (ROOT/k).stat().st_size),'entry metadata')
            data=z.read(f)
            need((data==sums if k=='SHA256SUMS' else hashlib.sha256(data).hexdigest()==manifest[k]),'archived bytes')
    lean={k:v for k,v in manifest.items() if k.endswith('.lean')}
    print('LEAN SOURCES OK',len(lean),hashlib.sha256(canonical(lean)).hexdigest())
    print('PACKAGE OK',output.name,len(manifest),'entries plus SHA256SUMS',output.stat().st_size,'bytes',flush=True)
    return output
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True,help='new external directory')
    parser.add_argument('--commit',help='also require a clean checkout of this exact Git tree')
    parser.add_argument('--quick-only',action='store_true')
    a=parser.parse_args()
    w=a.output.resolve()
    need(not w.is_relative_to(ROOT),'package outside checkout')
    info=s.verify(a.commit)
    files=s.index(ROOT)
    need(canonical(files)==SUMS.read_bytes(),'changed inventory')
    w.mkdir(exist_ok=False,parents=True)
    outputs=[write(w,TITLE+'-quick',reader(files))]
    if not a.quick_only:outputs.append(write(w,TITLE,files))
    need(s.verify(a.commit)==info,'checkout changed while packaging')
    (w/'PACKAGES.sha256').write_bytes(canonical({p.name:sha(p) for p in outputs}))
if __name__=='__main__':main()
