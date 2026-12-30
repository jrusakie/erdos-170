#!/usr/bin/env python3
"""Check the installed dependencies and, after a build, the compiled package.

usage: packages.py ROOT               revisions and origin of the 11 dependencies
       packages.py ROOT --built LOG   every module of the package compiled in LOG

Each dependency must be a Git checkout of the revision in lake-manifest.json, from
the listed address and without changes. No dependency may contain a compiled module
with the name of a module of this package, nor the compiled original question.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def need(condition, message):
    if not condition:
        sys.exit('PACKAGES FAIL ' + message)


def git(folder, *args):
    return subprocess.run(['git', '--no-optional-locks', '-C', folder, *args], check=True,
                          stdout=subprocess.PIPE, text=True).stdout.strip()


def objects(modules):
    return {Path(*m.split('.')).with_suffix('.olean' + part) for m in modules for part in ('', '.server', '.private')}


def dependencies(root, modules):
    manifest = json.loads((root / 'lake-manifest.json').read_text(encoding='utf-8'))
    installed = {p.name for p in (root / '.lake/packages').iterdir() if p.is_dir()}
    listed = {p['name'] for p in manifest['packages']}
    need(installed == listed, 'installed packages: ' + ' '.join(sorted(installed ^ listed)))
    count = 0
    for package in manifest['packages']:
        folder = root / '.lake/packages' / package['name']
        need(git(folder, 'rev-parse', 'HEAD') == package['rev'], 'revision of ' + package['name'])
        need(not git(folder, 'status', '--porcelain', '--untracked-files=no'), 'changed files in ' + package['name'])
        url = git(folder, 'remote', 'get-url', 'origin')
        need(url.removesuffix('.git') == package['url'].removesuffix('.git'), 'origin of ' + package['name'])
        compiled = folder / '.lake/build/lib/lean'
        number = sum(1 for _ in compiled.rglob('*.olean')) if compiled.is_dir() else 0
        count += number
        for path in list(objects(modules)) + [Path('FormalConjectures/ErdosProblems/170.olean')]:
            need(not (compiled / path).exists(), 'compiled ' + str(path) + ' in ' + package['name'])
        print('PACKAGE', package['name'], package['rev'], url, number, 'compiled modules')
    print('PACKAGES PASS', len(listed), 'revisions,', count, 'compiled dependency modules')


def built(root, modules, log):
    text = re.sub(r'\x1b\[[0-9;]*m', '', log.read_text(encoding='utf-8'))
    need('Build completed successfully' in text, 'the build did not finish')
    need(not re.search(r'error:|declaration uses .sorry|PANIC', text), 'errors or placeholders in the build')
    compiled = re.findall(r'\] Built ([\w.«»]+)(?=\s|$)', text)
    reused = re.findall(r'\] (?:Replayed|Fetched|Unpacked) ([\w.«»]+)(?=\s|$)', text)
    for module in modules:
        need(compiled.count(module) == 1, 'not compiled in this build: ' + module)
        need(module not in reused, 'taken from an earlier build: ' + module)
    library = root / '.lake/build/lib/lean'
    present = {p.relative_to(library) for p in library.rglob('*.olean*') if p.suffix != '.hash'}
    need(present == objects(modules), 'compiled files: ' + ' '.join(sorted(map(str, present ^ objects(modules)))))
    need(all((library / p).stat().st_size for p in present), 'empty compiled file')
    total = hashlib.sha256()
    for path in sorted(present):
        total.update((hashlib.sha256((library / path).read_bytes()).hexdigest() + '  ' + path.as_posix() + '\n').encode())
    others = [m for m in compiled if m not in modules]
    print(f'LEAN PROJECT Built={len(modules)}, Replayed=0, Fetched=0, Unpacked=0')
    print('COMPILED PASS', len(modules), 'of', len(modules), 'modules of this package,', len(present), 'object files,',
          total.hexdigest())
    print('COMPILED dependencies outside the Mathlib cache:', len(others),
          'modules,', sum(m.startswith('FormalConjectures') for m in others), 'of Formal Conjectures')


def main():
    root = Path(sys.argv[1])
    modules = (root / 'checks/modules.txt').read_text(encoding='utf-8').split()
    if len(sys.argv) == 4 and sys.argv[2] == '--built':
        built(root, modules, Path(sys.argv[3]))
    else:
        need(len(sys.argv) == 2, 'usage')
        dependencies(root, modules)


if __name__ == '__main__':
    main()
