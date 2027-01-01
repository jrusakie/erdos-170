#!/usr/bin/env python3
"""Tie the printed listings and both typeset documents to the recorded sources."""
from pathlib import Path
import hashlib, subprocess, sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def sha(f):
    with open(ROOT/f, 'rb') as src:
        return hashlib.file_digest(src,'sha256').hexdigest()
def expected():
    return ('INPUT upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf '
            '82b71d59880a073cdcd89f4086c5a52d6ae80025770662c35b768d9497ea9731 pdfplumber 0.11.9\n'
            'LISTINGS PASS 50 files, 39 Lean files, 6475 Lean lines\n'
            'RECOVER PASS 25 modules, 4211 lines\n'
            'PDF OK brief.pdf 4 pages 0 internal links 0 bookmarks 6 external links '
            +sha('paper/brief.pdf')+'\n'
            'ANCHORS OK 839 labels on their stated pages\n'
            'PDF OK constant.pdf 254 pages 2552 internal links 224 bookmarks 49 external links '
            +sha('paper/constant.pdf')+'\n')
def check(raw):
    if raw!=expected():
        raise ValueError('document verification transcript')
if __name__=='__main__':
    data=b''
    for command in ('lean/tools/recover.py','paper/check_pdf.py'):
        p=subprocess.run([sys.executable,'-IB',ROOT/command],stdout=subprocess.PIPE,check=True,cwd=ROOT)
        data+=p.stdout
    check(data.decode())
    sys.stdout.buffer.write(data)
