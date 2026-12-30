"""Reproduce the 2,744-module Linux tree with no restored project build.

Each job has a new checkout. Only a predecessor's verified output from this
same run may enter .lake/build. No project binaries are taken from the reference.
"""
from __future__ import annotations

import concurrent.futures as cf
import datetime as dt
import gzip
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
VER = REPO / 'verification'
sys.path.insert(0, str(VER))
import audit as a
from audit import need

REFERENCE = '55f2e9881f6606117ff66ff078cc4c994879f6d9'
TREE = '65a6bb78a8a9184208f13edc456331487bb47161'
DIGEST = 'ec5bf0c21a522518a787f91686bbb9837784e87df4d3b875143b857896ac3aaa'
ARCHIVE = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
PREFIX = 'Ruler170.FocusRun'
GROUPS = tuple('focus-%02d' % i for i in range(10))
PARTS = ('seed', 'core', *GROUPS, 'join')
PROJECT = VER / 'project'
OUT = PROJECT / '.lake/build/lib/lean'
BASE = Path(os.environ.get('RUNNER_TEMP', '/tmp')) / 'clean-436'
TOOLS = BASE / 'lean-4.36.0-linux'
VENDOR = BASE / 'vendor'
INBOX = BASE / 'in'
SEND = BASE / 'out'
EVIDENCE = BASE / 'report'
LTAR_URL = 'https://cache.mathlib.org/mathlib4-master/f/'
EXT = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
NOTATION = 'FormalConjecturesForMathlib.Computability.TuringMachine.Notation'
ROWS = {r['name']: r for r in a.lines('compiled.ndjson')}
PLAN = a.inventory()
SRC = PLAN['sources']
ORDER = PLAN['order']
BIN = TOOLS / 'bin'


def sha(path):
    need(path.is_file() and not path.is_symlink(), str(path))
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def put(p, obj):
    with p.open('x') as out:
        json.dump(obj, out, sort_keys=True, separators=(',', ':'))
        out.write('\n')


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def git(*args):
    return sp.check_output(['git', '-C', REPO, *args], text=True).strip()


def identity():
    rev = git('rev-parse', 'HEAD')
    need(git('rev-parse', 'HEAD:verification') == TREE, 'wrong verification tree')
    need(os.environ['GITHUB_REPOSITORY'] == 'jrusakie/erdos-170', 'repository')
    need(os.environ['GITHUB_SHA'] == rev == os.environ['WORKFLOW_SHA'], 'revision')
    need(os.environ['RUNNER_ENVIRONMENT'] == 'github-hosted', 'runner')
    need(os.environ.get('TARGET_REF', '') in ('', rev, REFERENCE), 'unsupported target')
    need(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'platform')
    return dict(reference=REFERENCE, tree=TREE, commit=rev, run=os.environ['GITHUB_RUN_ID'],
                attempt=os.environ['GITHUB_RUN_ATTEMPT'], source=a.ABI)


def groups():
    # Build nine common modules first. All 594 case proofs are then independent.
    seed = set()
    todo = ['Ruler170.FocusBranch']
    while todo:
        n = todo.pop()
        if n not in seed:
            seed.add(n)
            todo.extend(SRC[n]['own'])
    heavy = {n for n in SRC if n.startswith(PREFIX)}
    need(len(seed) == 9 and len(heavy) == 594, 'partition size')
    need(all(set(SRC[n]['own']) <= seed for n in heavy), 'case dependency')
    early = set(seed)
    for n in ORDER:
        if n not in heavy and set(SRC[n]['own']) <= early:
            early.add(n)
    pools = {g: set() for g in GROUPS}
    weights = dict.fromkeys(GROUPS, 0)
    for n in sorted(heavy, key=lambda x: (-ROWS[x]['elapsed'], x)):
        g = min(GROUPS, key=weights.get)
        weights[g] += ROWS[n]['elapsed']
        pools[g].add(n)
    pools.update(seed=seed, core=early-seed, join=set(SRC)-early-heavy)
    names = [n for s in pools.values() for n in s]
    need(len(names) == len(set(names)) == 2744 and set(names) == set(SRC), 'coverage')
    need(len(pools['core']) == 2118 and len(pools['join']) == 23 and
         a.TARGET in pools['join'], 'join boundary')
    return {k: [n for n in ORDER if n in pools[k]] for k in PARTS}


GROUP = groups()


def records(k):
    return json.loads(gzip.decompress((a.BASE / (k+'.json.gz')).read_bytes()))


def files_for(names):
    return {str(a.source(n).parent / k): h for n in names for k, h in ROWS[n]['outputs'].items()}


def totals(files):
    return a.digest(''.join(f'{files[k]}  {k}\n' for k in sorted(files, key=Path)).encode())


def check_tree(folder, files):
    paths = list(folder.rglob('*'))
    need(not any(p.is_symlink() for p in paths), 'unexpected symlink')
    need({str(p.relative_to(folder)) for p in paths if not p.is_dir()} == set(files), 'file inventory')
    for k, h in files.items():
        need(sha(folder/k) == h, 'output changed: '+k)


def fetch_lean():
    filename = 'lean-4.36.0-linux.tar.zst'
    file = BASE / filename
    url = 'https://github.com/leanprover/lean4/releases/download/v4.36.0/'+filename
    need(not TOOLS.exists() and not file.exists(), 'toolchain already present')
    sp.run(['curl', '-fsSL', '--proto', '=https', '--proto-redir', '=https',
            '--retry', '4', '--max-time', '480', '-o', file, url], check=True)
    need(sha(file) == ARCHIVE == a.read('clean.json')['release'], 'Lean release')
    sp.run(['tar', '--zstd', '-xf', file, '-C', BASE], check=True)
    file.unlink()
    tools = a.read('clean.json')['tools']
    for k, h in tools.items():
        need(sha(BIN / k) == h, 'tool '+k)
    version = sp.check_output([BIN/'lean', '--version'], text=True).strip()
    need(version == a.read('clean.json')['versions']['lean'], version)
    print(version, 'release SHA256', ARCHIVE, flush=True)


def archives():
    data = records('ltars')
    need(data['commit'] == PLAN['revisions']['mathlib'], 'Mathlib revision')
    rows = data['files']
    need(len({r['name'] for r in rows}) == len(rows) == 9117, 'archive count')
    need(all(re.fullmatch(r'[0-9a-f]{16}\.ltar', r['name']) for r in rows), 'archive name')
    return rows


def fetch_archives():
    # One download per external archive for the entire workflow. No project products.
    packed = SEND/'mathlib.pack'
    rows = archives()
    with tempfile.TemporaryDirectory(dir=BASE) as td, packed.open('xb') as out:
        for i in range(0, len(rows), 500):
            batch = rows[i:i+500]
            cfg = ''.join('url = "'+LTAR_URL+r['name']+'"\noutput = "'+r['name']+'"\n' for r in batch)
            sp.run(['curl', '-fsSL', '--proto', '=https', '--proto-redir', '=https',
                    '--retry', '4', '--retry-all-errors', '--connect-timeout', '20',
                    '--max-time', '120', '--parallel', '--parallel-max', '12',
                    '--config', '-'], input=cfg, text=True, cwd=td, check=True)
            for r in batch:
                f = Path(td)/r['name']
                data = f.read_bytes()
                need(len(data) == r['bytes'] and a.digest(data) == r['sha'], r['name'])
                out.write(data)
                f.unlink()
            print('Official Mathlib cache', i+len(batch), '/', len(rows), flush=True)
    print('Packed external archives', packed.stat().st_size, sha(packed))


def unpack_archives():
    rows = archives()
    inv = records('vendor')['files']
    VENDOR.mkdir()
    with (INBOX/'mathlib.pack').open('rb') as packed:
        for i in range(0, len(rows), 125):
            with tempfile.TemporaryDirectory(dir=BASE) as name:
                temp = Path(name)
                batch = rows[i:i+125]
                paths = []
                for r in batch:
                    data = packed.read(r['bytes'])
                    need(len(data) == r['bytes'] and a.digest(data) == r['sha'], r['name'])
                    path = temp/r['name']
                    path.write_bytes(data)
                    paths.append(str(path))
                sp.run([BIN/'leantar', '--jobs', '1', '-x', '-j', '-'], cwd=temp, check=True,
                       input=json.dumps(paths), text=True, env=dict(os.environ, RAYON_NUM_THREADS='1'))
                for r in batch:
                    start = r['trace'].removesuffix('.trace')
                    vendor = r['key'].split('/')[0]
                    for ext in EXT:
                        rel = r['key'].split('/lib/lean/', 1)[1]+ext
                        src, dst = temp/(start+ext), VENDOR/rel
                        pkg, digest, size = inv[rel]
                        need(pkg == vendor and not dst.exists() and src.stat().st_size == size
                             and sha(src) == digest, rel)
                        dst.parent.mkdir(parents=True, exist_ok=True)
                        src.rename(dst)
        need(not packed.read(1), 'trailing dependency bytes')
    check_tree(VENDOR, {k: v[1] for k, v in inv.items()})
    print('Verified', len(inv), 'external files, free bytes', shutil.disk_usage(BASE).free, flush=True)


def command(n):
    rel = a.source(n)
    extra = ['-Dpp.unicode.fun=true'] if n == NOTATION else []
    return ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false', *extra,
            '-o', '.lake/build/lib/lean/'+str(rel.with_suffix('.olean')), str(rel)]


def compile_one(n):
    source = PROJECT / a.source(n)
    need(sha(source) == SRC[n]['source'], 'source '+n)
    expected = files_for([n])
    need(not any((OUT/k).exists() for k in expected), 'existing output '+n)
    (OUT/a.source(n)).parent.mkdir(parents=True, exist_ok=True)
    paths = [OUT, TOOLS/'lib/lean']
    if VENDOR.is_dir():
        paths.append(VENDOR)
    env = dict(PATH=f'{BIN}:/usr/bin:/bin', LEAN_PATH=':'.join(str(p) for p in paths),
               LEAN_SYSROOT=str(TOOLS), HOME=str(BASE/'home'), TMPDIR=str(BASE/'tmp'),
               LANG='C.UTF-8', LEAN_ABORT_ON_PANIC='1', PYTHONDONTWRITEBYTECODE='1')
    for k in ('LEAN_NUM_THREADS', 'OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS',
              'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS',
              'NUMBA_NUM_THREADS', 'BLIS_NUM_THREADS'):
        env[k] = '1'
    args = command(n)
    started, tick = utc(), time.monotonic()
    t = BASE/'tmp'/(n+'.usage')
    proc = sp.run(['/usr/bin/time', '-f', '%e %U %S %M %x', '-o', t, BIN/'lean', *args],
                  cwd=PROJECT, env=env, capture_output=True, timeout=1500)
    elapsed = time.monotonic()-tick
    text = (proc.stdout+proc.stderr).decode()
    need(proc.returncode == 0, (n, proc.returncode, text[-1500:]))
    need(not any(x in text for x in ('sorryAx','uses ' + chr(96)+'sorry'+chr(96),"uses 'sorry'",
                                     'PANIC','error:','Lean.ofReduceBool','Lean.ofReduceNat')), n+' diagnostic')
    wall, user, system, rss, status = t.read_text().split()
    need(status == '0' and int(rss) > 0, n+' resource record')
    actual = {k: sha(OUT/k) for k in expected}
    need(actual == expected, ('byte mismatch', n, [k for k in actual if actual[k]!=expected[k]]))
    return dict(module=n, src=SRC[n]['source'], argv=args, start=started, end=utc(), seconds=elapsed,
                user=float(user), system=float(system), peak_kib=int(rss), exit=proc.returncode,
                stdout=proc.stdout.decode(), stderr=proc.stderr.decode(), objects=actual)


def schedule(part, ready):
    # Prioritize the longest remaining dependency path. Use prior elapsed times
    # only for scheduling. Shared mapped files inflate the sum of RSS values.
    costs = {}
    for n in reversed(GROUP[part]):
        costs[n] = costs.get(n, 0) + max(.1, ROWS[n]['elapsed'])
        for d in SRC[n]['own']:
            costs[d] = max(costs.get(d, 0), costs[n])
    order = sorted(GROUP[part], key=lambda x: (-costs[x], x))
    pending, running, results = set(order), {}, []
    weight = {n: max(256*1024**2, ROWS[n]['rss']) for n in order}
    concurrency = 2 if part in GROUPS else 3
    with cf.ThreadPoolExecutor(max_workers=concurrency) as threads:
        while pending or running:
            for n in order:
                if len(running) >= concurrency:
                    break
                if n not in pending or not set(SRC[n]['own']) <= ready:
                    continue
                if running and weight[n]+sum(weight[x] for x in running.values()) > 11*1024**3:
                    continue
                pending.remove(n)
                running[threads.submit(compile_one, n)] = n
            need(running, 'dependency cycle or missing input')
            done, _ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for future in done:
                n = running.pop(future)
                row = future.result()
                results.append(row)
                ready.add(n)
                if len(order) < 100 or len(results)%25==0 or not pending:
                    print(f'{part} {len(results)}/{len(order)} {n} {row["seconds"]:.2f} s', flush=True)
    return results


def pack(part):
    archive = SEND/(part+'.tar.zst')
    proc = sp.Popen(['zstd','-q','-3','-T2','-o',archive], stdin=sp.PIPE)
    try:
        with tarfile.open(fileobj=proc.stdin, mode='w|') as t:
            for name in sorted(files_for(GROUP[part])):
                t.add(OUT/name, arcname=name, recursive=False)
    finally:
        proc.stdin.close()
        need(proc.wait() == 0, 'compression')
    return sha(archive)


def unpack(part, expected_hash):
    archive = INBOX/(part+'.tar.zst')
    need(sha(archive) == expected_hash, 'transfer '+part)
    wanted = files_for(GROUP[part])
    proc = sp.Popen(['zstd','-qdc',archive], stdout=sp.PIPE)
    try:
        with tarfile.open(fileobj=proc.stdout, mode='r|') as t:
            for m in t:
                need(m.isreg() and m.name in wanted, 'unexpected archive entry')
                dst = OUT/m.name
                dst.parent.mkdir(parents=True, exist_ok=True)
                with dst.open('xb') as f:
                    shutil.copyfileobj(t.extractfile(m), f)
                need(sha(dst) == wanted.pop(m.name), 'transfer mismatch '+m.name)
        while proc.stdout.read(65536):
            pass
    finally:
        proc.stdout.close()
        need(proc.wait() == 0, 'decompression')
    need(not wanted, 'missing object')


def predecessors(part):
    if part == 'seed':
        return ()
    if part == 'join':
        return PARTS[:-1]
    return ('seed',)


def verify_rows(part, report, ident):
    need(report['part'] == part and report['identity'] == ident, 'run identity')
    need(report['lean_release'] == ARCHIVE and report['cache_restores'] == 0, 'compiler and cache')
    need(report['external'] == (9117 if part in ('core','join') else 0), 'dependency scope')
    need(set(report['parents']) == set(predecessors(part)), 'predecessor inventory')
    rows = report['modules']
    a.module_scope(rows, 'module', GROUP[part])
    seen = {n for k in predecessors(part) for n in GROUP[k]}
    for r in rows:
        n = r['module']
        need(set(SRC[n]['own']) <= seen and n not in seen, 'dependency order '+n)
        need(r['src'] == SRC[n]['source'] and r['argv'] == command(n), 'input '+n)
        need(r['exit']==0 and r['seconds']>0 and r['peak_kib']>0, 'process '+n)
        need(r['objects'] == files_for([n]), 'outputs '+n)
        need(report['started']<=r['start']<=r['end']<=report['finished'], 'time '+n)
        seen.add(n)
    need(report['digest'] == totals(files_for(GROUP[part])), 'group digest')


def check_reports(folder, ident):
    files, rows = {}, {}
    for k in PARTS:
        data = json.loads((folder/(k+'.json')).read_bytes())
        verify_rows(k, data, ident)
        for parent, h in data['parents'].items():
            need(h == sha(folder/(parent+'.json')), 'changed predecessor')
        for r in data['modules']:
            n = r['module']
            need(n not in rows and not (files.keys() & r['objects'].keys()), 'duplicate output')
            rows[n] = r
            files.update(r['objects'])
    need(set(rows)==set(SRC) and len(rows)==2744 and len(files)==13720, 'incomplete reconstruction')
    need(totals(files) == DIGEST == a.read('lin-verified.json')['combined_objects'], 'combined digest')
    return files, rows


def write_report(folder, ident, files, rows):
    root = a.TARGET
    info = dict(identity=ident, root=root, modules=len(rows), outputs=len(files), identical=len(files),
                objects_sha256=totals(files), project_build_cache_restores=0,
                mathlib_archives=9117, archive_sha256=ARCHIVE, commitments=a.D['compiled.ndjson'],
                time_utc=utc(), peak_per_module_kib=max(r['peak_kib'] for r in rows.values()),
                runner='GitHub-hosted Ubuntu 24.04 x86_64', ordinary_record=a.D['ordinary-pass.json'],
                commands='One Lean compiler process per source, with one Lean thread per process.',
                previous_receipt_workflow='verification-436.yml', parts={k:len(GROUP[k]) for k in PARTS})
    put(folder/'report.json', info)
    (folder/'objects.sha256').write_text(''.join(f'{files[k]}  {k}\n' for k in sorted(files, key=Path)))
    (folder/'sources.sha256').write_text(''.join(f"{SRC[n]['source']}  {a.source(n)}\n" for n in sorted(rows)))
    need(sha(folder/'objects.sha256') == DIGEST and sha(folder/'sources.sha256') == a.ABI, 'manifest')
    md = f"""# Erdős 170 · clean Lean 4.36.0 reconstruction

[Workflow run {ident['run']}](https://github.com/jrusakie/erdos-170/actions/runs/{ident['run']}) · attempt {ident['attempt']}

The GitHub-hosted jobs compiled **{len(rows):,} source modules** from the verification tree at
`{REFERENCE}` with zero restores of prior project builds. Each of the **{len(files):,} files**
matches its reference SHA-256 digest. The entry point is `{root}`.

| Input or result | SHA-256 |
| --- | --- |
| Lean sources | `{a.ABI}` |
| Compiled files | `{DIGEST}` |
| Reference compilation ledger | `{a.D['compiled.ndjson']}` |

The only compiled inputs from outside this run were the pinned Lean distribution
and the 9,117 external library archives from the official Mathlib cache.
The individual JSON files list every command, diagnostic, exit code, timing and output digest.
The earlier LeanChecker and independent-kernel checks have their own records.
This report establishes build reproducibility. It makes no claim of external mathematical review.
"""
    (folder/'REPORT.md').write_text(md)
    (folder/'SHA256SUMS').write_text(''.join(sha(p)+'  '+p.name+'\n' for p in sorted(folder.iterdir())))
    print(md, flush=True)
    if 'GITHUB_STEP_SUMMARY' in os.environ:
        with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as f:
            f.write(md)


def finish(ident):
    EVIDENCE.mkdir()
    for part in PARTS:
        src = (SEND if part=='join' else INBOX)/(part+'.json')
        shutil.copyfile(src, EVIDENCE/src.name)
    files, rows = check_reports(EVIDENCE, ident)
    check_tree(OUT, files)
    need(sha(PROJECT/a.source(a.TARGET))==SRC[a.TARGET]['source'], 'root source')
    need(a.inventory()==PLAN, 'source modification')
    write_report(EVIDENCE, ident, files, rows)


def certify(ident):
    files, rows = check_reports(EVIDENCE, ident)
    header = json.loads((EVIDENCE/'report.json').read_bytes())
    need(header['modules']==len(rows) and header['outputs']==len(files) and header['identity']==ident
         and header['identical']==13720 and header['root']==a.TARGET
         and header['objects_sha256']==DIGEST and header['project_build_cache_restores']==0, 'summary')
    need(sha(EVIDENCE/'objects.sha256')==DIGEST and sha(EVIDENCE/'sources.sha256')==a.ABI, 'manifests')
    names = {k+'.json' for k in PARTS} | {'report.json','REPORT.md','sources.sha256','objects.sha256'}
    need({p.name for p in EVIDENCE.iterdir()} == names | {'SHA256SUMS'}, 'file set')
    need((EVIDENCE/'SHA256SUMS').read_text() ==
         ''.join(sha(EVIDENCE/k)+'  '+k+'\n' for k in sorted(names)), 'hash set')
    obj = a.receipts(PLAN)
    need(obj == DIGEST and a.axioms()==170, 'reference binding')
    print('Cross-checked', len(rows), 'compilations and', len(files), 'products against', obj)


def run_part(part, ident):
    need(part in PARTS, 'unknown part')
    start = utc()
    need(not (PROJECT/'.lake').exists(), 'checkout already compiled')
    need(not any('.olean' in f.name or f.suffix in ('.ir','.ilean') for f in PROJECT.rglob('*')), 'prebuilt file')
    print('Initial project build inputs 0. No project build cache.', part, ident, flush=True)
    (BASE/'home').mkdir()
    (BASE/'tmp').mkdir()
    fetch_lean()
    if part in ('core','join'):
        unpack_archives()
    need(not (PROJECT/'.lake').exists(), 'precompiled project')
    OUT.mkdir(parents=True)
    ready, parents = set(), {}
    for dep in predecessors(part):
        incoming = INBOX/(dep+'.json')
        prior = json.loads(incoming.read_bytes())
        verify_rows(dep, prior, ident)
        parents[dep] = sha(incoming)
        unpack(dep, prior['tar_sha256'])
        ready.update(GROUP[dep])
    check_tree(OUT, files_for(ready))
    need(not ready.intersection(GROUP[part]), 'module already compiled')
    rows = schedule(part, ready)
    check_tree(OUT, files_for(ready))
    data = dict(identity=ident, part=part, started=start, finished=utc(), parents=parents,
                cache_restores=0, external=9117 if VENDOR.is_dir() else 0,
                lean_release=ARCHIVE, digest=totals(files_for(GROUP[part])), modules=rows)
    verify_rows(part, data, ident)
    if part != 'join':
        data['tar_sha256'] = pack(part)
    put(SEND/(part+'.json'), data)
    print('Compiled from source:', len(rows), 'matched products:', len(rows)*5, flush=True)
    if part == 'join':
        finish(ident)


def plan_test():
    need(a.receipts(PLAN)==DIGEST==totals(files_for(ORDER)), 'incorrect reference')
    need(len(archives())==9117 and a.axioms()==170, 'baseline')
    for k in PARTS:
        ready = {n for j in predecessors(k) for n in GROUP[j]}
        for n in GROUP[k]:
            need(set(SRC[n]['own'])<=ready and n not in ready, n+' dependency')
            ready.add(n)
        print(k, len(GROUP[k]), 'modules', flush=True)
    a.reject(lambda: a.module_scope(a.lines('compiled.ndjson')[:-1], 'name', SRC))
    print('Verified partition and reference digest', DIGEST)


if __name__ == '__main__':
    os.umask(0o077)
    stage, = sys.argv[1:]
    if stage == 'plan':
        plan_test()
    else:
        ident = identity()
        BASE.mkdir(parents=True, exist_ok=True)
        if stage == 'certify':
            certify(ident)
        else:
            SEND.mkdir()
            if stage == 'archives':
                fetch_archives()
            else:
                run_part(stage, ident)
