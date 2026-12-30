#!/usr/bin/env bash
# Run only in Linux, separately from any Lean toolchain installation.
# No system packages are installed. A failed checkout or build is retained.
set -euo pipefail
umask 077
cd -- "$(dirname -- "$0")"
base=$(pwd -P)
test "$base" = /srv/lean170/run
test "$(uname -s)-$(uname -m)" = Linux-x86_64
for tool in git python3 cargo rustc cc sha256sum flock; do command -v "$tool" >/dev/null; done
/usr/bin/python3 -c 'import sys; sys.exit(sys.version_info < (3,11))'
top=$(dirname -- "$base")
exec 9>"$top/nanoda-build.lock"
flock -n 9
src="$top/nanoda"
rev=7aa17cf6d5aca6a298db935f5a317076db2d1e25
lock=b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2
upstream=https://github.com/ammkrn/nanoda_lib.git
test ! -e "$src"
test ! -e "$top/nanoda-build.json"
workers=$(/usr/bin/python3 -B linux_workers.py)
start=$(date -u '+%Y-%m-%dT%H:%M:%SZ')
export GIT_TERMINAL_PROMPT=0 CARGO_INCREMENTAL=0
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_BUILD_TARGET CARGO_TARGET_DIR
mkdir -m 700 "$src"
git -C "$src" init -q
git -C "$src" fetch --no-tags --depth=1 "$upstream" "$rev"
git -C "$src" -c advice.detachedHead=false checkout -q --detach "$rev"
cd "$src"
verify_checkout() {
    test "$(git rev-parse HEAD)" = "$rev"
    printf '%s  Cargo.lock\n' "$lock" | sha256sum -c -
    test -z "$(git status --porcelain --untracked-files=normal)"
}
verify_checkout
test ! -e target
cargo --version
rustc --version --verbose
cargo build --locked --release --jobs "$workers" --target-dir "$src/target" 2>&1 | tee "$top/nanoda-cargo.log"
verify_checkout
test -x target/release/nanoda_bin
/usr/bin/python3 -B - "$base" "$rev" "$lock" "$workers" "$start" "$upstream" <<'PY'
from datetime import datetime, timezone
from pathlib import Path
import hashlib, json, os, subprocess, sys
base, rev, lock, workers, start, upstream = sys.argv[1:]
src = Path.cwd()
binary = src / 'target/release/nanoda_bin'
def sha(f):
    with open(f,'rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
def query(*args):
    return subprocess.check_output(args, text=True).strip()
if binary.resolve() != binary or sha(src/'Cargo.lock') != lock or query('git','rev-parse','HEAD') != rev:
    raise RuntimeError('source or binary changed')
record = dict(start=start, end=datetime.now(timezone.utc).isoformat(), source=upstream,
              revision=rev, lock=lock, sha256=sha(binary), path=str(binary),
              compiler=query('rustc','--version','--verbose'), cargo=query('cargo','--version'),
              jobs=int(workers), log=sha(src.parent/'nanoda-cargo.log'),
              provision=sha(Path(base)/'provision.sh'), flags=['--locked','--release'])
target=src.parent/'nanoda-build.json'
pending=target.with_suffix('.json.pending')
with pending.open('x') as out:
    json.dump(record,out,sort_keys=True,indent=2)
    out.write('\n')
    out.flush()
    os.fsync(out.fileno())
os.link(pending,target)
pending.unlink()
print('NANODA BUILT',rev,record['sha256'],'jobs',workers)
PY
