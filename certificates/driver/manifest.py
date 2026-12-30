"""manifest.py -- the list of distributed files with SHA-256.  `python3 certificates/driver/manifest.py --write` (maintainers) rewrites MANIFEST.json.

Covered: verify.py and everything under certificates/ except MANIFEST.json itself.  Documentation (*.md) is listed with its hash like every other file.
Roles: input = data from which the validation starts; stored = result of a run of the shipped code (recomputed by validate --full and compared by
regenerate); code; driver; document."""
import hashlib, json, os, sys
IGNORED = {'.DS_Store'}                                      # written by the macOS Finder, never read


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for b in iter(lambda: fh.read(1 << 20), b''): h.update(b)
    return h.hexdigest()


def present(root):
    out = ['verify.py'] if os.path.exists(os.path.join(root, 'verify.py')) else []
    for d, _, fs in os.walk(os.path.join(root, 'certificates')):
        for f in fs:
            p = os.path.relpath(os.path.join(d, f), root).replace(os.sep, '/')
            if f not in IGNORED and p != 'certificates/MANIFEST.json': out.append(p)
    return sorted(out)


def read(root):
    with open(os.path.join(root, 'certificates', 'MANIFEST.json'), encoding='utf-8') as fh: return json.load(fh)


def compare(root):
    """problems found (empty = the package is complete and unchanged)"""
    want = read(root)['files']; have = present(root); bad = ['missing: ' + p for p in want if p not in set(have)] + ['not in the manifest: ' + p for p in have if p not in want]
    for p in have:
        q = os.path.join(root, p)
        if os.path.islink(q): bad.append('symbolic link: ' + p)
        if p in want and (os.path.getsize(q) != want[p]['bytes'] or sha(q) != want[p]['sha256']): bad.append('changed: ' + p)
    return bad


def role(p, outputs):
    if p.endswith('.md'): return 'document'
    if p.startswith('certificates/code/'): return 'code'
    if p.startswith('certificates/data/'): return 'stored' if p[len('certificates/'):] in outputs else 'input'
    return 'driver'


def write(root):
    with open(os.path.join(root, 'certificates', 'steps.json'), encoding='utf-8') as fh: T = json.load(fh)['steps']
    outputs = {o for s in T if s['kind'] != 'generator' for o in s['outputs']}
    files = {p: dict(sha256=sha(os.path.join(root, p)), bytes=os.path.getsize(os.path.join(root, p)), role=role(p, outputs)) for p in present(root)}
    with open(os.path.join(root, 'certificates', 'MANIFEST.json'), 'w', encoding='utf-8') as fh:
        json.dump(dict(README='SHA-256 of every file of the certificate package; paths are relative to the root of the repository. Checked by: python3 verify.py integrity', files=files), fh, indent=1); fh.write('\n')
    return files


if __name__ == '__main__':
    R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if sys.argv[1:] == ['--write']: f = write(R); print('MANIFEST.json written: %d files, %.1f MB' % (len(f), sum(v['bytes'] for v in f.values()) / 1e6))
    else: b = compare(R); print('\n'.join(b) or 'OK'); sys.exit(1 if b else 0)
