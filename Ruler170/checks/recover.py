"""Recover the printed source of v2dery/AIRR using the monospaced column positions.
A local adaptation of the 170 intake extractor. Nothing in the input is executed.
An independent filename dictionary and digest check precede any installation.
"""
import hashlib,sys,re
from pathlib import Path
from collections import Counter
base=Path(__file__).resolve().parents[1]
pdfs={
 '0452d99444feb207c44edc2feeeb270c1fad212d8ec8cd8937f1324a73032a7d':'v2dery-2026-11-27',
 '82b71d59880a073cdcd89f4086c5a52d6ae80025770662c35b768d9497ea9731':'AIRR-2026-12-03'}
def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def expected():
    raw=(base/'upstream/listings.sha256').read_bytes()
    need(sha(raw)=='b29167cebb1d819005b57e98453e02bfa194269e4f23d6401d437d8cdb9342aa',
         'unexpected list of hashes')
    files={p:h for h,p in (s.split('  ') for s in raw.decode().splitlines())}
    need(len(files)==50,'wrong size')
    for p in files:
        need(re.fullmatch(r'(?:[\w-]+/)?[\w.-]+',p) and '..' not in p,'unsafe filename')
    return files

def recover(pdf,want):
    import pdfplumber
    import io
    buf=pdf.read_bytes()
    key=sha(buf)
    need(key in pdfs,'unexpected PDF')
    print('INPUT',pdfs[key],key,'pdfplumber',pdfplumber.__version__)
    blocks={}
    seen={}
    name=None
    with pdfplumber.open(io.BytesIO(buf)) as f:
        need(len(f.pages)==164,'unexpected length')
        for k,pg in enumerate(f.pages[26:],27):
            for line in pg.extract_text_lines(return_chars=True):
                t=line['text']
                if t.startswith('FILE '):
                    name=t[5:].strip()
                    need(name in want and name not in blocks,'unknown/duplicate file '+name)
                    blocks[name]=[]
                elif t.startswith('SHA256 '):
                    h=t.split()[-1]
                    need(name not in seen and h==want[name],f'printed checksum, page {k}')
                    seen[name]=h
                elif re.match(r'^\d{4}[+|]',t):
                    need(name in seen,f'unlabelled source, page {k}')
                    n=int(t[:4])
                    row=''
                    for ch in line['chars'][5:]:
                        col=round((ch['x0']-70.866)/5.4398)
                        need(col>=len(row),f'bad column, page {k}, line {n}')
                        row=row.ljust(col)+ch['text']
                    if t[4]=='|':
                        need(n==len(blocks[name])+1,f'gap, page {k}, line {n}')
                        blocks[name].append(row)
                    else:
                        need(n and n==len(blocks[name]),f'continuation, page {k}, line {n}')
                        blocks[name][-1]+=row
            pg.close()
    need(seen==want,'missing files')
    return {p:('\n'.join(lines)+'\n').encode() for p,lines in blocks.items()}

def source(src):
    want=expected()
    if src.is_dir():
        print('INPUT verified tree')
        raw={}
        for p in want:
            file=src/p
            need(file.resolve().is_relative_to(src.resolve()) and not file.is_symlink(),'link '+p)
            raw[p]=file.read_bytes()
    else:
        raw=recover(src,want)
    for p,h in want.items():
        need(sha(raw[p])==h,'mismatch: '+p)
    lean=[x for k,x in raw.items() if k.endswith('.lean')]
    lines=sum(x.count(b'\n') for x in lean)
    need(len(lean)==39 and lines==6475,'unexpected Lean inputs')
    print('LISTINGS PASS',len(raw),'Lean files',len(lean),'lines',lines)
    return raw

def materialize(src,out):
    need(not out.exists(),'need a fresh destination')
    raw=source(src)
    out.mkdir(exist_ok=False,parents=True)
    for k,data in raw.items():
        (out/k).parent.mkdir(exist_ok=True,parents=True)
        (out/k).write_bytes(data)

if __name__=='__main__':materialize(Path(sys.argv[1]),Path(sys.argv[2]))
