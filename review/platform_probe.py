#!/usr/bin/env python3
"""Check the local process monitor independently of the mathematical computation.

This disposable test uses CPython, not Lean. It neither creates a stage record
nor supplies inputs to a verification. No compiler or network is required.
"""
import argparse
import json
import shutil
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import audit
import records
from source import need


def probe(work):
    base = work.resolve()
    for name in ('guard.py', 'linux_guard.py', 'linux_workers.py'):
        shutil.copyfile(HERE / 'drivers' / name, base / name)
    for name in ('home', 'tmp', 'project', 'evidence'):
        (base / name).mkdir()
    # Only the layout of the environment is exercised. No toolchain is opened.
    records.put(base / 'evidence/settings.json', {'toolchain': str(base / 'unused')})
    sys.path.insert(0, str(base))
    import guard

    backend = 'linux_guard' if sys.platform == 'linux' else 'guard'
    need(guard.run.__module__ == backend and guard.host.__module__ == backend, 'wrong monitor')
    state = guard.host(True)
    need(state['disk'] >= 10 * guard.G, 'the process monitor requires 10 GiB of free space')
    need(guard.safe(state, state) is None, 'host not ready for a measurement')
    names = []
    for case, code in [('positive', 0), ('negative', 29)]:
        tag = 'probe/' + case
        names.append(tag)
        program = ('import sys,time; print(sum(range(10000))); time.sleep(.5); '
                   'raise SystemExit(int(sys.argv[1]))')
        command = [sys.executable, '-IBS', '-c', program, str(code)]
        rejected = False
        try:
            guard.run(tag, command, seconds=30, period=.05)
        except RuntimeError:
            if code == 0:
                raise
            rejected = True
        need(rejected == (code != 0), 'unexpected monitor decision')
        event = guard.get(base / 'evidence' / (tag + '.json'))
        need(event['exit'] == code and event['stop'] is None, 'unrelated process failure')
        need(event['samples'] > 0 and event['argv'] == guard.PREFIX + command, 'monitor sample')
    records.processes(base / 'evidence', base, names, records.redactor(base, None))
    observed = audit.processes_read(base / 'processes.jsonl')
    need(set(observed) == set(names), 'process coverage')
    for tag, expected in zip(names, (0, 29), strict=True):
        detail, out, _, _ = observed[tag]
        need(detail['exit'] == expected and out == '49995000\n', 'record readback')
    return {'system': sys.platform, 'monitor': backend, 'success': 0, 'rejection': 29}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, help='existing parent of the temporary directory')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=args.directory) as tmp:
        result = probe(Path(tmp))
    print('PROCESS MONITOR PASS', json.dumps(result, sort_keys=True))
