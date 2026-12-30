#!/usr/bin/env python3
"""Run one phase and attest its raw output, UTC interval and resource usage.

Use a separate reports directory for each run. Each invocation has exactly
one child process. Darwin reports bytes and Linux reports KiB. The peak is
the largest individual RSS in the tree, not the sum of simultaneous RSS.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import platform
import re
import resource
import subprocess
import sys
import time


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds').replace('+00:00', 'Z')


def main():
    directory, name, command = Path(sys.argv[1]), sys.argv[2], sys.argv[3:]
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]+', name) or not command:
        sys.exit('MEASURE FAIL phase or command')
    directory.mkdir(parents=True, exist_ok=True)
    metadata = directory / (name + '.json')
    log_path = directory / (name + '.log')
    if metadata.exists() or log_path.exists():
        sys.exit('MEASURE FAIL phase already recorded. Preserve the run and use a new directory.')
    source = Path(__file__).with_name('sources.sha256')
    source_sha = sha256(source.read_bytes()).hexdigest()
    start, clock = stamp(), time.monotonic()
    h = sha256()
    with log_path.open('xb') as log:
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for line in process.stdout:
            h.update(line)
            log.write(line)
            log.flush()
            sys.stdout.buffer.write(line)
            sys.stdout.buffer.flush()
        code = process.wait()
    elapsed = time.monotonic() - clock
    end = stamp()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak = usage.ru_maxrss
    if platform.system() == 'Darwin':
        peak = (peak + 1023) // 1024
    if code < 0:
        code = 128 - code
    if code == 0 and log_path.stat().st_size == 0:
        print('MEASURE FAIL empty output')
        code = 97
    info = dict(phase=name, system=platform.system(), machine=platform.machine(),
                utc_start=start, utc_end=end, elapsed=round(elapsed, 6),
                user_seconds=round(usage.ru_utime, 6), sys_seconds=round(usage.ru_stime, 6),
                max_rss_kb=int(peak), exit_status=code, log=log_path.name,
                bytes=log_path.stat().st_size, sha256=h.hexdigest(), source_list_sha256=source_sha)
    with metadata.open('x', encoding='utf-8') as f:
        f.write(json.dumps(info, indent=2, sort_keys=True) + '\n')
    row = [name, start, f'{elapsed:.1f}', f'{peak/1024:.0f}', str(code)]
    with (directory / 'status.tsv').open('a', encoding='utf-8') as table:
        table.write('\t'.join(row) + '\n')
    print(f'PHASE {name} exit {code}, {elapsed:.1f} s, peak {peak/1024:.0f} MiB', flush=True)
    return code


if __name__ == '__main__':
    sys.exit(main())
