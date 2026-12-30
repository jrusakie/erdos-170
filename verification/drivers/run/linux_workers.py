"""Available Linux workers for the private Clouding 16 vCPU allocation."""
import os
from pathlib import Path


def capacity():
    n = min(16, len(os.sched_getaffinity(0)))
    # Honor inherited quotas even under a transient systemd service.
    root = Path('/sys/fs/cgroup')
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if line.startswith('0::'):
            here = root / line[3:].lstrip('/')
            if '..' in here.parts:
                here = root
            for d in (here, *here.parents):
                cfg = d / 'cpu.max'
                if cfg.is_file():
                    quota, period = cfg.read_text().split()
                    if quota != 'max':
                        n = min(n, max(1, (int(quota) + int(period) - 1) // int(period)))
                if d == root:
                    break
    return n


if __name__ == '__main__':
    print(capacity())
