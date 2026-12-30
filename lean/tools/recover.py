#!/usr/bin/env python3
"""Write recovered/ from the Lean listings printed in the CC0 manuscript.

usage: recover.py [--listings DIR]

Input   upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf, the unmodified 164-page PDF.
Output  recovered/, 25 modules for Lean 4.36. The directory must not exist.

1. The PDF must have the pinned SHA-256. Its text is read by column position.
2. Each of the 50 printed files must have the SHA-256 printed beside it, and the
   same value in upstream/listings.sha256. Nothing in a listing is executed.
3. The 25 listings needed here are ported from Lean 4.24 to Lean 4.36 by the
   replacements in this file and in port-fixes.json. No proof step is deferred.
4. Every output must have the SHA-256 recorded in checks/recovered.sha256.

Any difference stops the program before a file is written. The only library
outside the Python standard library is pdfplumber (requirements.txt). With
--listings DIR the 50 files are read from a directory instead of the PDF, under
the same digests.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PDF = 'upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf'
PDF_SHA = '82b71d59880a073cdcd89f4086c5a52d6ae80025770662c35b768d9497ea9731'
LIST_SHA = 'b29167cebb1d819005b57e98453e02bfa194269e4f23d6401d437d8cdb9342aa'
PAGES, FIRST_LISTING_PAGE = 164, 27


def need(condition, message):
    if not condition:
        sys.exit('RECOVER FAIL ' + message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digests(path):
    rows = [line.split('  ') for line in path.read_text(encoding='utf-8').splitlines()]
    need(all(len(r) == 2 and re.fullmatch('[0-9a-f]{64}', r[0]) for r in rows), 'malformed ' + path.name)
    table = {name: digest for digest, name in rows}
    need(len(table) == len(rows), 'duplicate name in ' + path.name)
    for name in table:
        need(re.fullmatch(r'(?:[\w-]+/)*[\w.-]+', name) and '..' not in name, 'unsafe name ' + name)
    return table


def read_pdf(want):
    import pdfplumber
    raw = (ROOT / PDF).read_bytes()
    need(sha(raw) == PDF_SHA, 'unexpected PDF')
    print('INPUT', PDF, PDF_SHA, 'pdfplumber', pdfplumber.__version__)
    blocks, seen, name = {}, {}, None
    with pdfplumber.open(io.BytesIO(raw)) as pdf:
        need(len(pdf.pages) == PAGES, 'unexpected number of pages')
        for number, page in enumerate(pdf.pages[FIRST_LISTING_PAGE - 1:], FIRST_LISTING_PAGE):
            for line in page.extract_text_lines(return_chars=True):
                text = line['text']
                if text.startswith('FILE '):
                    name = text[5:].strip()
                    need(name in want and name not in blocks, 'unknown or repeated file ' + name)
                    blocks[name] = []
                elif text.startswith('SHA256 '):
                    printed = text.split()[-1]
                    need(name not in seen and printed == want[name], f'printed digest, page {number}')
                    seen[name] = printed
                elif re.match(r'^\d{4}[+|]', text):
                    need(name in seen, f'source without a file name, page {number}')
                    index, row = int(text[:4]), ''
                    for char in line['chars'][5:]:
                        column = round((char['x0'] - 70.866) / 5.4398)
                        need(column >= len(row), f'column, page {number}, line {index}')
                        row = row.ljust(column) + char['text']
                    if text[4] == '|':
                        need(index == len(blocks[name]) + 1, f'gap, page {number}, line {index}')
                        blocks[name].append(row)
                    else:
                        need(index and index == len(blocks[name]), f'continuation, page {number}')
                        blocks[name][-1] += row
            page.close()
    need(seen == want, 'missing files')
    return {k: ('\n'.join(rows) + '\n').encode() for k, rows in blocks.items()}


def read_directory(folder, want):
    print('INPUT listings from a directory')
    out = {}
    for name in want:
        path = folder / name
        need(path.is_file() and not path.is_symlink(), 'missing listing ' + name)
        out[name] = path.read_bytes()
    return out


def once(text, old, new):
    need(text.count(old) == 1, 'replacement is not unique: ' + old[:80])
    return text.replace(old, new)


def port(name, text, fixes):
    """Lean 4.24 listing -> Lean 4.36 module. Imports, visibility and renamed lemmas."""
    imports = list(re.finditer(r'^import \S+.*$', text, re.M))
    need(imports, 'no imports in ' + name)
    cut = imports[-1].end()
    head = re.sub(r'^import ', 'public import ', text[:cut], flags=re.M)
    first = 'public import ' + imports[0].group()[7:]
    head = once(head, first, 'module\n\n' + first)
    text = head + '\n\n@[expose] public section' + text[cut:]
    text = re.sub(r'^private (?=(?:noncomputable )?(?:def|abbrev|structure) )', '', text, flags=re.M)
    text = re.sub(r'\b(integrable|integral|continuous)_finset_sum\b', r'\1_finsetSum', text)
    # These two order lemmas exchanged their names between the two Mathlib versions.
    text = re.sub(r'(?<!\.)\badd_le_add_(left|right)\b',
                  lambda m: 'add_le_add_' + ('left' if m[1] == 'right' else 'right'), text)
    for old, new in (('Measure.finset_sum_apply', 'Measure.finsetSum_apply'),
                     ('Polynomial.finset_sum_coeff', 'Polynomial.finsetSum_coeff'),
                     ('Finsupp.finset_sum_apply', 'Finsupp.finsetSum_apply'),
                     ("mul_le_mul_left'", 'mul_le_mul_right')):
        text = text.replace(old, new)
    for old, new in fixes.get(name, []):
        text = once(text, old, new)
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--listings', type=Path, help='directory with the 50 printed files')
    options = parser.parse_args()
    out = ROOT / 'recovered'
    need(not out.exists(), 'recovered/ already exists; use a clean copy or remove it yourself')
    raw_list = (ROOT / 'upstream/listings.sha256').read_bytes()
    need(sha(raw_list) == LIST_SHA, 'unexpected upstream/listings.sha256')
    want = digests(ROOT / 'upstream/listings.sha256')
    need(len(want) == 50, 'expected 50 listings')
    listings = read_directory(options.listings, want) if options.listings else read_pdf(want)
    for name, digest in want.items():
        need(sha(listings[name]) == digest, 'digest of listing ' + name)
    lean = [data for name, data in listings.items() if name.endswith('.lean')]
    print('LISTINGS PASS', len(listings), 'files,', len(lean), 'Lean files,',
          sum(data.count(b'\n') for data in lean), 'Lean lines')

    fixes = json.loads((ROOT / 'tools/port-fixes.json').read_text(encoding='utf-8'))
    target = digests(ROOT / 'checks/recovered.sha256')
    result = {}
    for path, digest in target.items():
        module = path.removeprefix('recovered/').removesuffix('.lean').replace('/', '.')
        source = path.removeprefix('recovered/')
        if source not in listings:
            source = 'exact-constant/' + source
        need(source in listings, 'no listing for ' + module)
        text = port(module, listings[source].decode('utf-8'), fixes).encode()
        need(sha(text) == digest, 'digest of ported module ' + module + ' is ' + sha(text))
        result[path] = text
    need(set(fixes) <= {p.removeprefix('recovered/').removesuffix('.lean').replace('/', '.') for p in result},
         'replacement for an absent module')
    for path, text in result.items():
        (ROOT / path).parent.mkdir(parents=True, exist_ok=True)
        (ROOT / path).write_bytes(text)
    print('RECOVER PASS', len(result), 'modules,', sum(t.count(b'\n') for t in result.values()), 'lines')


if __name__ == '__main__':
    main()
