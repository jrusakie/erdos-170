#!/usr/bin/env python3
"""Check the files that decide the result against checks/sources.sha256.

usage: inventory.py ROOT [--write]

The list covers the Lean sources written here, the project files, the inputs in
upstream/, the scripts and the expected outputs. The 25 recovered modules have
their own list, checks/recovered.sha256, and are checked too when present.
--write renews checks/sources.sha256 after an intended change.
"""
import hashlib
from pathlib import Path
import sys
import re

FOLDERS = ('Ruler170', 'checks', 'tools', 'upstream')
FILES = ('Erdos170.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'requirements.txt', 'verify.sh')
LIST = 'checks/sources.sha256'


def need(condition, message):
    if not condition:
        sys.exit('INVENTORY FAIL ' + message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def combined(paths):
    rows = ''.join(digest(p) + '  ' + n + '\n' for n, p in sorted(paths.items()))
    return hashlib.sha256(rows.encode('utf-8')).hexdigest()


def table(path):
    out = {}
    for line in path.read_text(encoding='utf-8').splitlines():
        value, name = line.split('  ', 1)
        need(name not in out, 'repeated ' + name)
        need(re.fullmatch('[0-9a-f]{64}', value) and Path(name).as_posix() == name
             and '..' not in Path(name).parts and not Path(name).is_absolute(), 'invalid row ' + name)
        out[name] = value
    return out


def main():
    root = Path(sys.argv[1]).resolve()
    paths = [root / name for name in FILES]
    for folder in FOLDERS:
        paths += [p for p in (root / folder).rglob('*') if p.is_file() or p.is_symlink()]
    need(not any(p.is_symlink() for p in paths), 'symbolic link')
    names = {p.relative_to(root).as_posix(): p for p in paths}
    names.pop(LIST, None)
    if sys.argv[2:] == ['--write']:
        (root / LIST).write_text(''.join(digest(names[n]) + '  ' + n + '\n' for n in sorted(names)), encoding='utf-8')
        print('WROTE', LIST, len(names))
        return
    listed = table(root / LIST)
    need(set(listed) == set(names), 'files: ' + ' '.join(sorted(set(listed) ^ set(names))))
    for name, value in listed.items():
        need(digest(names[name]) == value, 'changed file ' + name)
    print('INVENTORY', digest(root / LIST), len(listed), 'files unchanged')
    authored = {n: p for n,p in names.items() if n.endswith('.lean')}
    print('LEAN SOURCES OK', len(authored), combined(authored))
    recovered = table(root / 'checks/recovered.sha256')
    if (root / 'recovered').exists():
        present = {p.relative_to(root).as_posix() for p in (root / 'recovered').rglob('*') if not p.is_dir()}
        need(present == set(recovered), 'recovered files: ' + ' '.join(sorted(present ^ set(recovered))))
        complete = {n: p for n,p in authored.items() if not n.startswith('checks/')}
        for name, value in recovered.items():
            target = root / name
            need(target.is_file() and not target.is_symlink() and digest(target) == value, 'changed file ' + name)
            complete[name] = target
        print('LEAN MODULES OK', len(complete), combined(complete))
        print('INVENTORY recovered', len(recovered), 'files unchanged')
    modules = (root / 'checks/modules.txt').read_text(encoding='utf-8').split()
    wanted = {n.removeprefix('recovered/').removesuffix('.lean').replace('/', '.')
              for n in list(recovered) + [n for n in listed if n == 'Erdos170.lean' or n.startswith('Ruler170/')]}
    need(modules == sorted(wanted), 'checks/modules.txt')
    need(len(recovered) == 25, 'recovered module count')
    print('INVENTORY PASS', len(modules), 'modules')


if __name__ == '__main__':
    main()
