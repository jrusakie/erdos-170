#!/usr/bin/env bash
# Build the long paper and the four-page note in a new directory.
# bash paper/build.sh [--offline] OUTPUT   (Tectonic 0.17.0, Python 3)
set -euo pipefail
export SOURCE_DATE_EPOCH=1798588800 TZ=UTC LC_ALL=C
source_dir=$(cd "$(dirname "$0")" && pwd)
if [[ $# -lt 1 ]]; then echo "give a new output directory" >&2; exit 2; fi
mode=online
if [[ "$1" == --offline ]]; then mode=offline; shift; fi
if [[ $# != 1 ]]; then echo "usage: bash paper/build.sh [--offline] NEW_DIRECTORY" >&2; exit 2; fi
out=$1
tectonic="${TECTONIC:-tectonic}"
python="${PYTHON:-python3}"
"$tectonic" --version | grep -Fx 'Tectonic 0.17.0'
if [[ -e "$out" || -L "$out" ]]; then echo "existing output path" >&2; exit 2; fi
mkdir -p "$(dirname "$out")"
target=$(cd "$(dirname "$out")" && pwd)/$(basename "$out")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$source_dir"/{constant,brief,preamble}.tex "$work/"
mkdir "$work/sections"
cp "$source_dir"/sections/*.tex "$work/sections/"
"$python" -I -B - "$work" <<'PY'
from pathlib import Path
import sys
files=sorted(Path(sys.argv[1]).rglob('*.tex'))
for p in files:
    p.read_bytes().decode('ascii')
print('ASCII OK',len(files),'TeX sources')
PY
for paper in constant brief; do
    (
        cd "$work"
        set -- -X compile --untrusted -k --keep-logs
        if [[ "$mode" == offline ]]; then set -- "$@" -C; fi
        "$tectonic" "$@" "$paper.tex" 2>&1 | tee "$paper.run"
        test -s "$paper.pdf"
        test -s "$paper.log"
        test -s "$paper.aux"
        if grep -inE 'undefined (references|citations)|(Reference|Citation) .* undefined|multiply defined|Missing character|(Over|Under)full ..box|LaTeX Warning|Package .*Warning|^warning:|^error:' "$paper.log" "$paper.run"; then
            echo "check typesetting diagnostics" >&2
            exit 1
        fi
    )
done
mkdir "$target"
cp "$work"/{constant,brief}.{pdf,aux,log,run} "$work/constant.toc" "$work/constant.out" "$target/"
if [[ -f "$work/brief.out" ]]; then cp "$work/brief.out" "$target/"; fi
echo "Both papers built in $target"
