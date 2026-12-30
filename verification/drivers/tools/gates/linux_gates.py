#!/usr/bin/env python3
"""Install Linux bindings and run the original isolated #170 gate drivers.

This is not a Lean compiler, a kernel, a remote coordinator, or a submission tool.
The sole writable target is the designated Linux run tree.
"""
import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
EXTENSION = BASE / 'linux_control.py.in'
ORIGINAL = '990c13be727fd34cdb7ec7e427967b30492d76145c1a028c00b121b5278cf480'
PINS = {
    'validate.py': 'eee234892ef70cd3a95c9b943d02d803d67844fedca75085f726be27b291c42c',
    'adversarial.py': '55b082d16f4b5f8475cb5ec2a24042db09555a14f33fe20327a702e39194266d',
    'resolution.py': 'f0cc85a0c19b4f114defdfe87ff2656650795b74dcaa1accc289849663fe3cff',
    'recheck_resolution.py': 'e49f44e34fca16c7afb7793983e342e1f9041dcb75b1785e2bdd639327b61b13',
    'equality.py': 'e2565e777a1326de22d7b094f2bb995ae7ee1b39de913d169a4139124f865e3c',
    'querycontrol.py': '43efe5964fc90c583530e3fb2b856e88639b7df450764e11baddd9fe074e5744',
    'streamcontrol.py': '97d7f6feacbd92032993f1658d4c3790092847abe5e169fe4a0b94fdda2d26f9',
    'official.py': '006f905738b1aa85273c1f6efc9bcacebfedaacb537fdee24b296a2de8d459cb',
    'official_single.py': '8ebacb678838789856b80f7229bba407a295805b5c5b3cdd80e44d38dd584c9e',
    'evidence/check-sources.json': '148986be1fcb32fb093b8f955913c5e185f815f6ea3051f457839bb81ddd26e7',
    'evidence/plan.json': '5b7c7e231df36616d1f39dcbb271a240b2383c768e68b0dd14b1a614b49a42e6',
    'evidence/dependencies.lock.json': 'ea5a72e7a90e692d770b3e93dc3f2bef4c79307f5376cf47224652fd17c6a392',
    'evidence/notation-flag.json': '5322d8246ac9bc559f49f593655b2369d5908e0322fe2f98ccff2b7891394b1c',
    'evidence/reviewed-warnings-01.json': '0ca089decd6836eeb302235bcf2ef71b4ad4ff296e8afbfc6fe6701499dbc8ea',
    'negative/fixtures.json': '020591baafd1a1659bc33c277b29e531c264d80d7ef39776daf8836ce2e4404e',
    'companion/CheckResolution.lean': '383cc0bb16d8aa6919d8a2af77778774cb1820d9e7967578e388fe5ce233add4',
    'project/lakefile.toml': '9f9735983ff4cf9e3e5d7ca33210d417f054190743e744705f544e0716f15027',
    'project/lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
    'project/lake-manifest.json': 'fd842a619be0e333f6e8fac00ca0a11e77ad721d78afba015ac1ba8b66b92bee',
}
VALIDATE = ('headers', 'routeheads', 'axioms', 'original', 'slot', 'types', 'weights',
            'extra', 'arithmetic', 'typesbad', 'weightsbad', 'extrabad')
ADDITIONAL = {'Equality': 'equality.py', 'RejectedEquality': 'equality.py',
              'SecantAudit': 'querycontrol.py', 'StreamAudit': 'streamcontrol.py'}
FIXTURES = ('receipts', 'original', 'removed', 'weaker', 'openHole', 'extraAxiom',
            'Width.lean', 'MissingBlock.lean')
KERNEL = ('compile', 'ordinary', 'fresh')
BAD = {'removed', 'weaker', 'Width.lean', 'MissingBlock.lean'}
BINDING = 'linux-gates-inputs.json'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(f):
    with open(f, 'rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def adapt(source):
    """Reuse the pinned predicates and original APIs. Replace only platform bindings."""
    require(hashlib.sha256(source.encode()).hexdigest() == ORIGINAL, 'unexpected control.py')
    start = source[:source.index('def confirm_inputs():')]
    funcs = source[source.index('def prerequisite():'):source.index('def check_build(')]
    body = start + funcs
    changes = {
        'cwd=P,seconds=90,rss=4*G,base=None': 'cwd=P,seconds=300,rss=10*G,base=None',
        'from guard import *': '''from guard import *
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import os, sys, re, json, shutil, time, hashlib, subprocess as sp''',
        "PY=B.parent/'env/certificates/bin/python'": "PY=Path('/usr/bin/python3')",
        "SCOPE=get(E/'clean.json')": "SCOPE=get(E/'cloud-build-pass.json')",
        "NANO=B.parent/'ship-run/work/lean/nanoda_lib/target/release/nanoda_bin'":
            "NANO=B.parent/'nanoda/target/release/nanoda_bin'",
        "NANO_SHA='22b163a68062ec4931a74f0deb2d11cd849270123741e877d8867dbd26dcf306'":
            """NANO_BUILD=B.parent/'nanoda-build.json'
NANO_SHA=get(NANO_BUILD)['sha256'] if NANO_BUILD.is_file() else None""",
        "lock=(B/'building.lock').open('a')": """fd=os.environ.get('LINUX_GATES_FD')
    lock=(B/'building.lock').open('a') if fd is None else os.fdopen(int(fd),'a')
    need(os.path.samefile(lock.fileno(), B/'building.lock'), 'wrong inherited lock')""",
        "['/usr/bin/time','-l','/usr/bin/nice','-n','19']": 'list(map(str,PREFIX))',
        'Segmentation fault|Abort trap|Bus error':
            'Segmentation fault|Abort trap|Bus error|terminated by signal|Aborted \\(core dumped\\)',
    }
    for key, value in changes.items():
        require(body.count(key) == 1, ('unsupported control API', key))
        body = body.replace(key, value)
    result = body.rstrip() + '\n\n' + EXTENSION.read_text()
    compile(result, 'control.py', 'exec')
    return result.encode()


def inputs(root):
    """Freeze Linux evidence independently of the unmodified historical pins."""
    values = {}
    paths = [*PINS, 'guard.py', 'evidence/cloud-build-pass.json',
             'evidence/built.json', 'evidence/vendor.json', 'evidence/ltars.json']
    paths += [str(p.relative_to(root)) for p in (root / 'companion').glob('*.lean')]
    for name in paths:
        f = root / name
        require(f.resolve() == f and f.is_file(), ('input path', f))
        values[name] = digest(f)
        if name in PINS:
            require(values[name] == PINS[name], ('unexpected source', name))
    return values


def install(root, action):
    e = root / 'evidence'
    active = root / 'control.py'
    backup = e / 'control-original.py.txt'
    require(active.resolve() == active and backup.resolve() == backup, 'control paths')
    if action == 'prepare' and not backup.exists():
        require(digest(active) == ORIGINAL, 'Linux work tree requires the original controller')
        with backup.open('xb') as f:
            f.write(active.read_bytes())
    adapted = adapt(backup.read_text())
    actual = active.read_bytes()
    require(actual == adapted or (action == 'prepare' and digest(active) == ORIGINAL),
            'refusing to replace changed control.py')
    record = dict(files=inputs(root), installer=digest(__file__), extension=digest(EXTENSION))
    record['files'].update({'control.py': hashlib.sha256(adapted).hexdigest(),
                            'evidence/control-original.py.txt': ORIGINAL})
    if action == 'prepare' and not (e / BINDING).exists():
        for pattern in ('gates/lin*', 'negative/lin*', 'neg-lin-*', 'resolution/lin*',
                        'resolution*.json', 'resolution.tsv', 'linux-gates-*.json',
                        'lin*-verified.json'):
            require(not any(e.glob(pattern)), ('preexisting gate record', pattern))
        for directory in ('checks', 'companion', 'negative'):
            for f in (root / directory).rglob('*'):
                require(not f.is_symlink() and not (f.is_file() and
                        ('.olean' in f.name or f.name.endswith(('.ir', '.ir.sig', '.ilean')))),
                        ('preexisting gate artifact or link', f))
        with (e / BINDING).open('x') as out:
            json.dump(record, out, sort_keys=True, indent=2)
            out.write('\n')
    require(record == json.loads((e / BINDING).read_text()), 'changed gate inputs')
    if actual != adapted:
        with tempfile.NamedTemporaryFile(dir=root, delete=False) as out:
            out.write(adapted)
            out.flush()
            os.fsync(out.fileno())
        os.replace(out.name, active)


def gate_record(c, step, token='lin'):
    tag = 'gates/' + token + '-' + step
    passed = c.log(tag + '.pass', 'json')
    r = c.get(passed)
    driver = ADDITIONAL.get(step, 'validate.py')
    for field, value in dict(which=step, tag=tag, ledger=c.sha(c.E / 'compiled.ndjson'),
                             proof=c.sha(c.E / 'plan.json'), common=c.sha(c.B / 'control.py'),
                             verification=c.sha(c.B / driver), supervisor=c.sha(c.B / 'guard.py')).items():
        c.same(r[field], value, tag + ' ' + field)
    binding = (c.B / 'companion' / (step + '.lean') if step in ADDITIONAL
               else c.E / 'check-sources.json')
    c.same(r['inputs'], c.sha(binding), tag + ' inputs')
    for f, h in r.get('additions', {}).items():
        c.same(h, c.sha(c.B / 'companion' / f), 'additional ' + f)
    if step == 'verify':
        f = c.E / (token + '-verified.json')
        c.same(r['receipt'], c.sha(f), 'integrity tally')
        t = c.get(f)
        require(t['sources'] == 2744 and t['outputs'] == 13720 and t['vendor_checked']
                and t['work'] == r['ledger'] and t['sources_digest'] == c.PLAN['sha256'],
                'incomplete tally')
    else:
        c.same(r['receipt'], c.sha(c.log(tag, 'json')), tag + ' receipt')
        d = c.verify_receipt(tag, int(step.endswith('bad') or step == 'RejectedEquality'))
        c.same(d['supervisor'], r['supervisor'], tag + ' supervisor')
        c.same(d['environment']['LEAN_PATH'], c.env(c.PATHS)['LEAN_PATH'], tag + ' search')
    return {'receipt': r['receipt'], 'pass': c.sha(passed)}


def negative_record(c, step):
    path = c.E / ('neg-lin-' + step + '.json')
    r = c.get(path)
    c.same(r['test'], step, 'fixture name')
    for field, f in [('fixture', c.B / 'negative/fixtures.json'), ('common', c.B / 'control.py'),
                     ('code', c.B / 'adversarial.py'), ('build', c.E / 'built.json')]:
        c.same(r[field], c.sha(f), step + ' ' + field)
    checks = {}
    for typ in (('Sound', 'Planted') if step in KERNEL else ('',)):
        if step == 'receipts':
            continue
        tag = 'negative/lin-' + (typ + '-' if typ else '') + step
        d = c.verify_receipt(tag, int(step in BAD or (typ == 'Planted' and step != 'compile')))
        c.same(d['supervisor'], c.sha(c.B / 'guard.py'), tag + ' supervisor')
        paths = [c.B / 'negative/kernel/out'] if typ else c.PATHS
        c.same(d['environment'], c.env(paths), tag + ' environment')
        if typ:
            expected = ([c.BIN / 'lean', '-j1', '-DElab.async=false', '-o', 'out/' + typ + '.olean',
                         typ + '.lean'] if step == 'compile' else
                        [c.BIN / 'leanchecker', '-v', *(['--fresh'] if step == 'fresh' else []), typ])
            c.same(d['argv'][5:], list(map(str, expected)), tag + ' command')
            c.same(d['cwd'], str(c.B / 'negative/kernel'), tag + ' cwd')
        checks[tag] = c.sha(c.log(tag, 'json'))
    return {'pass': c.sha(path), 'checks': checks}


def collect(c, selector):
    """Re-open proofs of every terminal result and both sides of each rejection."""
    c.prerequisite()
    checks = {step:gate_record(c, step) for step in ('verify', *VALIDATE, *ADDITIONAL)}
    negative = {step:negative_record(c, step) for step in (*FIXTURES, *KERNEL)}
    rootfile = c.log('gates/lin-axioms.roots', 'json')
    rows = c.get(rootfile)
    printed = c.printed_axioms(c.readlog('gates/lin-axioms'))
    c.same([n for n, _ in printed], c.ROOTS, 'axiom roots')
    c.same(dict(printed), rows, 'axiom report')
    c.same({a for vs in rows.values() for a in vs}, c.STANDARD, 'axiom union')
    c.need(all(set(v) <= c.STANDARD for v in rows.values()), 'axioms')
    headers = c.log('gates/lin-headers.span', 'json')
    span = c.get(headers)
    c.same(set(span['closures'][c.ROOT]), set(c.PLAN['order']), 'full closure')
    sizes = {k:len(v) for k,v in span['closures'].items()}
    c.same(sizes, {c.ROOT:2744, c.QUESTION:2731, 'Ruler170.FocusDetermination':2727,
                   'Ruler170.FastSigns':372, 'Ruler170.WeightRule':17}, 'closure sizes')
    f = c.log('gates/lin-original.comparison', 'json')
    original = c.get(f)
    c.same(original['source'], c.PLAN['statement'], 'statement')
    folder = c.C / 'work/sharp/route/statement/FormalConjectures/ErdosProblems'
    c.same({p.name:c.sha(p) for p in folder.iterdir() if p.is_file()},
           original['objects'], 'isolated statement files')
    private = c.B / 'negative/kernel/out'
    c.need(all((private / (n + '.olean')).is_file() for n in ('Sound', 'Planted')), 'kernel fixtures')
    return dict(binding=c.sha(c.E / BINDING), build=c.sha(c.E / 'built.json'),
                ledger=c.sha(c.E / 'compiled.ndjson'), plan=c.sha(c.E / 'plan.json'),
                gates=checks, negative=negative, roots=c.sha(rootfile), root_count=len(rows),
                closures=sizes, headers=c.sha(headers), original=c.sha(f),
                kernel={p.name:c.sha(p) for p in private.iterdir() if p.is_file()},
                resolution=selector.confirm_resolution(True))


def workers(c):
    """Up to six gates, accounting for shared mappings. Preserve 4 GiB of headroom."""
    gb = 2 ** 30
    mem = int(next(line.split()[1] for line in Path('/proc/meminfo').read_text().splitlines()
                   if line.startswith('MemAvailable:'))) * 1024
    cap = Path('/sys/fs/cgroup/memory.max')
    if cap.is_file() and cap.read_text().strip().isdigit():
        current = int(cap.with_name('memory.current').read_text())
        mem = min(mem, int(cap.read_text()) - current)
    mem = min(mem, c.host(True)['available'])
    require(mem >= 8 * gb, 'gate jobs need 4 GiB plus 4 GiB in reserve')
    return min(6, len(os.sched_getaffinity(0)), mem // (4*gb) - 1)


def later_checks(c):
    """Bind the final integrity check to the same official and independent runs."""
    e = c.E
    files = {k:e / (k + '-pass.json') for k in ('ordinary', 'fresh', 'independent')}
    record = {k:c.sha(v) for k,v in files.items()}
    ordinary, fresh, other = (c.get(files[k]) for k in ('ordinary', 'fresh', 'independent'))
    for data in (ordinary, fresh, other):
        c.same(data['build'], c.sha(e / 'cloud-build-pass.json'), 'same Linux build')
    c.same(ordinary['checked'], len(c.PLAN['order']), 'ordinary count')
    c.same(ordinary['ledger'], c.sha(e / 'ordinary.ndjson'), 'ordinary ledger')
    c.same(ordinary['resolution'], c.sha(e / 'resolution-pass.json'), 'same single selections')
    c.same(fresh['ordinary'], record['ordinary'], 'fresh after ordinary')
    c.same(fresh['target'], c.ROOT, 'full proof root')
    c.same(fresh['receipt'], c.sha(e / 'official/fresh.json'), 'fresh record')
    rr = c.verify_receipt('official/fresh')
    c.same(rr['argv'][5:], [str(c.BIN / 'leanchecker'), '-v', '--fresh', c.ROOT], 'fresh arguments')
    c.same(c.readlog('official/fresh'), 'replaying ' + c.ROOT + ' with --fresh\n', 'fresh report')
    c.same(other['fresh'], record['fresh'], 'independent after fresh')
    c.same(other['origin'], c.sha(e / 'external/linux-start.json'), 'independent checks')
    c.need(c.NANO_SHA is not None, 'missing private Nanoda build')
    c.same(c.sha(c.NANO_BUILD), c.get(e / 'external/linux-start.json')['nanoda'], 'Nanoda receipt')
    return record


def operate(c, lock, phase):
    import official_single as selector
    e = c.E
    passed, final = e / 'linux-gates-pass.json', e / 'linux-gates-end.json'
    (e / 'gates').mkdir(exist_ok=True)
    env = os.environ.copy()
    env['LINUX_GATES_FD'] = str(lock.fileno())
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    for k in ('PYTHONPATH', 'PYTHONHOME'):
        env.pop(k, None)

    def perform(args):
        subprocess.run([c.PY, '-Bu', *args], env=env, cwd=c.B,
                       pass_fds=(lock.fileno(),), check=True)

    def once(path, *args):
        if not path.exists():
            perform(args)
        require(path.is_file() and path.resolve() == path, ('missing phase result', args))

    if phase == 'run':
        if not passed.exists():
            once(e / 'gates/lin-verify.pass.json', 'validate.py', 'lin', 'verify')
            gate_record(c, 'verify')
            pending = [(e / 'gates' / ('lin-' + step + '.pass.json'),
                        ADDITIONAL.get(step, 'validate.py'), 'lin', step)
                       for step in (*VALIDATE, *ADDITIONAL)]
            pending += [(e / ('neg-lin-' + step + '.json'), 'adversarial.py', 'lin', step)
                        for step in FIXTURES]
            pending.insert(0, (e / 'resolution-pass.json', 'resolution.py', 'lin'))
            jobs = workers(c)
            print('CONCURRENT INDEPENDENT GATES', jobs, flush=True)
            with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
                tasks = [pool.submit(once, *job) for job in pending]
                try:
                    for done in concurrent.futures.as_completed(tasks):
                        done.result()
                except BaseException:
                    for task in tasks:
                        task.cancel()
                    raise
            # One kernel replay at a time, including the two rejection fixtures.
            for step in KERNEL:
                once(e / ('neg-lin-' + step + '.json'), 'adversarial.py', 'lin', step)
                negative_record(c, step)
            record = collect(c, selector)
            c.put(passed, dict(utc=c.utc(), jobs=jobs, evidence=record))
        else:
            c.same(c.get(passed)['evidence'], collect(c, selector), 'rechecked Linux gates')
        print('LINUX GATES PASS', c.sha(passed), flush=True)
        return
    original = c.get(passed)
    c.same(original['evidence'], collect(c, selector), 'initial Linux gates')
    later = later_checks(c)
    once(e / 'resolution-end.json', 'recheck_resolution.py', 'linend')
    last = c.get(e / 'resolution-end.json')
    c.same(last['initial'], original['evidence']['resolution'], 'same selector')
    c.same(last['script'], c.sha(c.B / 'recheck_resolution.py'), 'resolution driver')
    trials = c.get(e / 'resolution-pass.json')['trials']
    c.same(set(last['records']), set(trials), 'resolution recheck coverage')
    for n, rec in last['records'].items():
        c.same(rec['sha'], c.sha(c.log(rec['tag'], 'json')), 'selection receipt')
        r, old = c.verify_receipt(rec['tag']), c.verify_receipt(trials[n]['tag'])
        for key in ('argv', 'cwd', 'environment', 'stdout_sha', 'supervisor', 'exit', 'stop'):
            c.same(r[key], old[key], (n, key))
        c.same(rec['printed'], r['stdout_sha'], n + ' report')
        c.need(original['utc'] <= c.get(e / 'independent-pass.json')['utc'] <= r['start']['utc'],
               ('recheck chronology', n))
    once(e / 'gates/linend-verify.pass.json', 'validate.py', 'linend', 'verify')
    validation = gate_record(c, 'verify', 'linend')
    initial, latest = [c.get(e / (k + '-verified.json')) for k in ('lin', 'linend')]
    first_time, last_time = initial.pop('utc'), latest.pop('utc')
    c.same(initial, latest, 'repeated Linux integrity check')
    c.need(first_time <= original['utc'] <= last['utc'] <= last_time, 'gate order')
    c.same(later, later_checks(c), 'later records changed')
    result = dict(initial=c.sha(passed), later=later, resolution=c.sha(e / 'resolution-end.json'),
                  final=validation, scope='gate and resolution integrity only')
    if not final.exists():
        c.put(final, dict(utc=c.utc(), evidence=result))
    c.same(c.get(final)['evidence'], result, 'final gate record')
    print('LINUX GATES END', c.sha(final), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('prepare', 'run', 'close'))
    parser.add_argument('--root', required=True, type=Path)
    args = parser.parse_args()
    require(sys.platform == 'linux' and sys.version_info >= (3, 11), 'Linux and Python 3.11+ required')
    root = args.root.resolve(strict=True)
    require(root == Path('/srv/lean170/run'), 'wrong Linux run directory')
    os.umask(0o077)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(root))
    with (root / 'building.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        install(root, args.action)
        import control as c
        require(c.B == root and c.T == root.parent / 'toolchain', 'unexpected Linux bindings')
        require(len(c.PREFIX) == 5 and list(map(str, c.PREFIX))[:2] == ['/usr/bin/time', '-f']
                and list(map(str, c.PREFIX))[-2:] == ['/usr/bin/env', '--'], 'unexpected supervisor')
        c.prerequisite()
        if args.action == 'prepare':
            print('LINUX GATES PREPARED', digest(c.E / BINDING), flush=True)
        else:
            operate(c, lock, args.action)


if __name__ == '__main__':
    main()
