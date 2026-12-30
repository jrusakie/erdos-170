#!/usr/bin/env python3
"""Independent Linux checks after both official replays of the same #170 build."""
from concurrent.futures import ThreadPoolExecutor
import os
import time
from control import *
import external as ext
import independent_audit as audit
import merged
import witness
from linux_workers import capacity

BASE = ext.BASE
STEPS = BASE / 'steps'
START = BASE / 'linux-start.json'
END = E / 'independent-pass.json'
AX = 'lin'
ACTIONS = ('static', 'graph', 'export', 'missing', 'substitution', 'pair', 'merged',
           'index', 'body', 'nano-intact', 'nano-type', 'nano-value', 'nano-page',
           'alter', 'cross', 'nano-full')
SCRIPTS = ('guard.py', 'control.py', 'provision.sh', 'linux_workers.py', 'external.py',
           'packet.py', 'merged.py', 'witness.py', 'independent_audit.py', 'independent.py',
           'companion/MergedAudit.lean', 'checks/lean/FocusCross.lean', 'checks/lean/UnionAudit.lean',
           'checks/roots.tsv', 'checks/weight_targets.txt')


def anchors():
    prerequisite()
    cloud = sha(E / 'cloud-build-pass.json')
    gate_file = E / 'linux-gates-pass.json'
    gates = get(gate_file)['evidence']
    same(gates['build'], sha(E / 'built.json'), 'gates and build')
    same(gates['ledger'], sha(E / 'compiled.ndjson'), 'gates and ledger')
    same(gates['plan'], sha(E / 'plan.json'), 'gates and plan')
    same(gates['closures'][ROOT], len(PLAN['order']), 'entire project under root')
    old = get(E / 'ordinary-pass.json')
    fresh = get(E / 'fresh-pass.json')
    same(old['checked'], len(PLAN['order']), 'ordinary scope')
    same(old['ledger'], sha(E / 'ordinary.ndjson'), 'ordinary ledger')
    same(old['resolution'], sha(E / 'resolution-pass.json'), 'ordinary paths')
    same(old['build'], cloud, 'ordinary build')
    same(fresh['build'], cloud, 'fresh build')
    same(fresh['ordinary'], sha(E / 'ordinary-pass.json'), 'ordered checks')
    same(fresh['target'], ROOT, 'largest root')
    same(fresh['receipt'], sha(E / 'official/fresh.json'), 'fresh receipt')
    r = verify_receipt('official/fresh')
    same(r['argv'][5:], [str(BIN / 'leanchecker'), '-v', '--fresh', ROOT], 'fresh command')
    same(r['environment']['LEAN_PATH'], env(PATHS)['LEAN_PATH'], 'fresh path')
    same(readlog('official/fresh'), 'replaying ' + ROOT + ' with --fresh\n', 'fresh output')
    same(r['supervisor'], sha(B / 'guard.py'), 'fresh supervisor')
    same(SCOPE['tools']['leanexport'], sha(BIN / 'leanexport'), 'exporter')
    ax = 'gates/' + AX + '-axioms'
    gate = get(log(ax + '.pass', 'json'))
    same(gate['ledger'], sha(E / 'compiled.ndjson'), 'axiom inventory')
    same(gate['receipt'], sha(log(ax, 'json')), 'axiom receipt')
    verify_receipt(ax)
    same(gates['roots'], sha(log(ax + '.roots', 'json')), 'gate roots')
    table = get(log(ax + '.roots', 'json'))
    same(set(table), set(ROOTS), 'root coverage')
    same(dict(printed_axioms(readlog(ax))), table, 'printed axioms')
    need(all(set(row) <= STANDARD for row in table.values()), 'nonstandard axiom')
    receipt = B.parent / 'nanoda-build.json'
    nano = get(receipt)
    same(nano['path'], str(NANO), 'Nanoda binary path')
    same(nano['revision'], '7aa17cf6d5aca6a298db935f5a317076db2d1e25', 'Nanoda source')
    same(nano['lock'], 'b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2', 'Cargo lock')
    same(nano['sha256'], sha(NANO), 'fresh Linux Nanoda hash')
    same(nano['sha256'], NANO_SHA, 'Nanoda pin')
    same(nano['log'], sha(B.parent / 'nanoda-cargo.log'), 'Cargo log')
    same(nano['provision'], sha(B / 'provision.sh'), 'provisioning script')
    same(query(['/usr/bin/git', '-C', str(NANO.parents[2]), 'status', '--porcelain']), '', 'Nanoda checkout')
    files = [B / n for n in SCRIPTS] + list((C / 'python').glob('*.py'))
    need(all(p.resolve() == p for p in files + [NANO, receipt]), 'unexpected symbolic link')
    return dict(build=cloud, gates=sha(gate_file), built=sha(E / 'built.json'), plan=sha(E / 'plan.json'),
                ordinary=sha(E / 'ordinary-pass.json'), fresh=sha(E / 'fresh-pass.json'),
                roots=sha(log(ax + '.roots', 'json')), axioms=sha(log(ax + '.pass', 'json')),
                nanoda=sha(receipt), scripts={str(p.relative_to(B)): sha(p) for p in files})


def write_once(path, record):
    pending = path.with_suffix('.' + str(time.time_ns()) + '.pending')
    put(pending, record)
    os.link(pending, path)
    pending.unlink()


def step_path(name):
    return STEPS / (name + '.json')


def load_step(name):
    record = get(step_path(name))
    same(record['name'], name, 'step name')
    same(record['origin'], sha(START), 'step origin')
    for f, h in record['records'].items():
        p = BASE / f
        ext.pathcheck(p)
        same(sha(p), h, 'step record ' + f)
    return record['token']


def run_step(name, threads):
    token = 'lin-' + name + '-' + str(time.time_ns())
    print(utc(), 'START', name, token, 'workers', threads, flush=True)
    records = []
    tag = 'external/' + name + '-' + token
    if name == 'static':
        checked(tag, [PY, '-Bu', B / 'packet.py', 'controls'], seconds=120, rss=G)
        need('STATIC CONTROLS PASS ' in readlog(tag), 'static controls')
    elif name == 'merged':
        merged.launch(token, 'MergedAudit')
        merged.inspect(token, load_step('graph'), token)
        records.extend([log(tag + '.binding', 'json'), BASE / ('merged-summary-' + token + '.json')])
    elif name == 'body':
        witness.positive_control()
        witness.check_locked(load_step('export'), token)
        records.append(BASE / ('body-paths-' + token + '.json'))
    else:
        mode = name
        args = []
        if name == 'pair':
            ex = load_step('export')
            args = [load_step('graph'), ex, AX]
            records.append(BASE / ('aligned-' + ex + '.json'))
        elif name == 'index':
            args = [load_step('export')]
            records.append(BASE / ('index-lock-' + token + '.json'))
        elif name in ('cross', 'alter'):
            args = [load_step('index')]
            tag = 'external/cross-' + ('intact' if name == 'cross' else 'alter') + '-' + token
        elif name.startswith('nano-'):
            mode = 'nano'
            args = [load_step('export'), name.removeprefix('nano-'), str(threads)]
            records.append(log(tag + '.binding', 'json'))
        elif name == 'graph':
            records.append(BASE / ('inventory-' + token + '.json'))
        else:
            need(name in ('export', 'missing', 'substitution'), name)
        ext.run_locked(mode, token, *args)
        records.append(BASE / ('pass-' + mode + '-' + token + '.json'))
    if name != 'body':
        records.append(log(tag, 'json'))
    write_once(step_path(name), dict(name=name, token=token, origin=sha(START), end=utc(),
                                    records={str(f.relative_to(BASE)):sha(f) for f in records}))
    print(utc(), 'FINISHED', name, token, flush=True)


def group(*jobs):
    # RSS limits below in GiB. Keep a reserve for Linux and the controller.
    todo = []
    for name, memory in jobs:
        if step_path(name).exists():
            print(utc(), 'REUSING CHECKED STEP', name, load_step(name), flush=True)
        else:
            todo.append((name, memory))
    while todo:
        h = host(True)
        need(not safe(h, h), ('unsafe host', h))
        quota = capacity()
        budget = h['available'] // G - 4
        batch = []
        for name, memory in todo:
            if len(batch) >= quota or memory > budget:
                break
            batch.append(name)
            budget -= memory
        need(batch, ('insufficient memory headroom', h, todo[0]))
        nano = [n for n in batch if n.startswith('nano-')]
        spare = quota - len(batch)
        with ThreadPoolExecutor(max_workers=len(batch)) as pool:
            running = []
            for n in batch:
                workers = 1
                if n in nano:
                    workers += spare // len(nano) + int(nano.index(n) < spare % len(nano))
                running.append(pool.submit(run_step, n, workers))
            for job in running:
                job.result()
        del todo[:len(batch)]


def main():
    need(B == Path('/srv/lean170/run') and sys.platform == 'linux', 'Clouding Linux only')
    lock = batchlock()
    begin = anchors()
    STEPS.mkdir(parents=True, exist_ok=True)
    if START.exists():
        same(get(START), begin, 'different build or controls')
    else:
        write_once(START, begin)
    # Levels of the dependency graph. No second complete replay during Nanoda.
    group(('graph',10), ('export',11), ('static',1))
    group(('missing',10), ('substitution',10))
    group(('pair',3), ('merged',11))
    group(('index',2), ('body',4), ('nano-intact',4), ('nano-type',4),
          ('nano-value',4), ('nano-page',4))
    group(('alter',11), ('cross',11))
    group(('nano-full',9))
    tokens = {name: load_step(name) for name in ACTIONS}
    data = audit.cross_checks(begin['built'], begin['roots'], tokens['body'])
    static = audit.timing('external/static-' + tokens['static'])
    same(begin, anchors(), 'changed proof, tools or audit inputs')
    record = dict(build=begin['build'], fresh=begin['fresh'], origin=sha(START),
                  steps={name:sha(step_path(name)) for name in ACTIONS}, static=static, checks=data)
    if END.exists():
        old = get(END)
        old.pop('utc')
        same(old, record, 'different independent record')
    else:
        write_once(END, dict(utc=utc(), **record))
    print('INDEPENDENT PASS', sha(END), data['declarations'], data['term_pairs'], flush=True)


if __name__ == '__main__':
    main()
