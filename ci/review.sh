#!/usr/bin/env bash
# Usage with one new path outside a clean checkout:
#   bash ci/review.sh --sources . ../run
#   bash ci/review.sh --cache   . ../run
#   bash ci/review.sh --full    . ../run
# See REPRODUCIBILITY.md for the two installations and the historical layout.
set -euo pipefail
ulimit -c 0
test "$#" = 3 || { echo "usage: $0 --sources|--cache|--full PROJECT RUN" >&2; exit 64; }
mode=$1
KIT=$(cd "$(dirname "$0")/.." && pwd -P)
target=$(cd "$2" && pwd -P)
PYTHON=${PYTHON:-python3}
export PYTHON PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 CARGO_BUILD_JOBS=1 CARGO_JOBS=1
export GIT_OPTIONAL_LOCKS=0 GIT_TERMINAL_PROMPT=0 LEAN_ABORT_ON_PANIC=1 MATHLIB_NO_CACHE_ON_UPDATE=1
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_CC ELAN_TOOLCHAIN LAKE_HOME LAKE_PKG_URL_MAP LAKE_CONFIG \
 LAKE_CACHE_SERVICE LAKE_CACHE_KEY LAKE_CACHE_ARTIFACT_ENDPOINT LAKE_CACHE_REVISION_ENDPOINT \
 MATHLIB_CACHE_GET_URL MATHLIB_CACHE_BASE_URL MATHLIB_CACHE_FROM MATHLIB_CACHE_REPO_SCOPE \
 GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE LAKE_OVERRIDE_URLS LAKE_PACKAGES_DIR MATHLIB_CACHE_DIR
run=$("$PYTHON" -IB -c 'from pathlib import Path
import sys
a,b=map(lambda x:Path(x).resolve(),sys.argv[1:])
if a==b or a in b.parents or b in a.parents:sys.exit("use an independent output path")
print(b)' "$target" "$3")
case "$mode" in
  --sources) mkdir "$run"; mkdir "$run/work" ;;
  --cache|--full) test -s "$run/reports/start.json"; test -d "$run/work" ;;
  *) echo "unknown phase $mode" >&2; exit 64 ;;
esac
out=$run/reports
project=$("$PYTHON" -IB "$KIT/ci/facts.py" layout "$target")
case "$project" in lean|Short170) ;; *) exit 70 ;; esac
export LEAN_REPORTS=$out/lean LEAN_SCRATCH=$run/work/lean
cd "$target/$project"
phase170() {
  local key=$1
  if [[ "$project" = lean ]]; then
    bash verify.sh "$@"
  else
    if [[ "$key" = fresh ]]; then key=fresh-$2; fi
    "$PYTHON" -B "$KIT/lean/checks/measure.py" "$LEAN_REPORTS" "$key" \
      "$PYTHON" -B "$KIT/ci/legacy.py" "$key" "$run/work"
  fi
}
if [[ "$mode" = --sources ]]; then
  test ! -e .lake
  "$PYTHON" -IB "$KIT/ci/facts.py" start "$target" "$out" >"$run/initial.log"
  cp "$run/initial.log" "$out/inventory.log"
  {
    cat "$out/inventory.log"
    date -u +%FT%TZ
    uname -srm
    "$PYTHON" --version
    "$PYTHON" -IB -c 'from importlib.metadata import distributions
print("\n".join(sorted(d.name+"=="+d.version for d in distributions())))'
    git --version
    df -h .
  } | tee "$out/environment.txt"
  if [[ "$project" = lean ]]; then
    phase170 clean
    phase170 sources
    phase170 scan
  else
    phase170 sources
  fi
  test ! -e .lake
elif [[ "$mode" = --cache ]]; then
  test ! -e .lake
  {
    lean --version
    lake --version
    cargo --version
    rustc --version
  } | tee -a "$out/environment.txt"
  phase170 prepare
  # The prepare phase runs lake exe cache get in an empty private Mathlib cache.
  test ! -e .lake/build
  "$PYTHON" -IB "$KIT/ci/facts.py" pins "$target" >"$out/pins-before-build.json"
  test -s "$out/pins-before-build.json"
else
  test -s "$out/pins-before-build.json"
  test ! -e .lake/build
  phase170 build
  phase170 axioms
  phase170 statement
  if [[ "$project" = lean ]]; then phase170 comparator; fi
  phase170 leanchecker
  phase170 kernel
  phase170 nanoda
  phase170 external
  phase170 controls
  # One root per CLI invocation, sequentially, including all of its imports.
  export LEAN_NUM_THREADS=1
  if [[ "$project" = lean ]]; then
    phase170 fresh Ruler170.Limit
    phase170 fresh Ruler170.Attainment
    phase170 summary
  else
    phase170 fresh Short170
  fi
  "$PYTHON" -B "$KIT/ci/report.py" finish "$target" "$out"
  "$PYTHON" -B "$KIT/ci/report.py" check "$out"
  test -s "$out/REPORT.md" && test -s "$out/report.json"
fi
