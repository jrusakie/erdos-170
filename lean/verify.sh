#!/usr/bin/env bash
# Check the Lean part of this edition. Run from any directory:
#
#   bash lean/verify.sh PHASE [ARGUMENT]
#
# Phases, in order. Each may be run alone once the earlier ones it needs have passed.
#
#   clean        no compiled file and no generated source is present
#   sources      file hashes, recovery of 25 modules from the PDF, comparison of the text
#   scan         search for unfinished proofs and trust shortcuts
#   prepare      Lean version, pinned dependencies, official Mathlib cache
#   build        lake build, with every module of the package really compiled
#   axioms       types of the main theorems and axioms of every declaration
#   statement    identities, controls and altered versions against the original module
#   comparator   `lake comparator` between the original module and this one
#   leanchecker  leanchecker, ordinary mode, on each entry of checks/modules.txt
#   kernel       replay of the whole closure at trust level 0, with altered copies
#   nanoda       build Nanoda from its pinned source (needs cargo)
#   external     export and Nanoda, with altered inputs
#   controls     altered copies of the package that the checks above must reject
#   fresh ROOT   leanchecker --fresh on one root, Ruler170.Limit or Ruler170.Attainment
#   summary      table of the phases run, in REPORTS/SUMMARY.md
#
#   offline      clean, sources, scan
#   all          every phase, stopping at the first failure
#
# Logs go to LEAN_REPORTS (default lean/reports) and large temporary files to
# LEAN_SCRATCH (default lean/scratch). NANODA_BIN selects another checker binary.
# The script never deletes a build. It refuses to start from one.
set -euo pipefail
ulimit -c 0

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPORTS=${LEAN_REPORTS:-$HERE/reports}
SCRATCH=${LEAN_SCRATCH:-$HERE/scratch}
PYTHON=${PYTHON:-python3}
LEAN_VERSION=4.36.0
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
NANODA_COMMIT=7aa17cf6d5aca6a298db935f5a317076db2d1e25
NANODA_LOCK=b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2
ROOTS=(Ruler170.Limit Ruler170.Attainment)
LIB=$HERE/.lake/build/lib/lean
PACKAGES=$HERE/.lake/packages
QUESTION=FormalConjectures/ErdosProblems/170
QUESTION_MODULE='FormalConjectures.ErdosProblems.«170»'

# Nothing inherited may redirect Lean, Lake, Git or the caches.
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_CC ELAN_TOOLCHAIN LAKE_HOME LAKE_PKG_URL_MAP LAKE_CONFIG \
  LAKE_CACHE_SERVICE LAKE_CACHE_KEY LAKE_CACHE_ARTIFACT_ENDPOINT LAKE_CACHE_REVISION_ENDPOINT \
  MATHLIB_CACHE_GET_URL MATHLIB_CACHE_BASE_URL MATHLIB_CACHE_FROM MATHLIB_CACHE_REPO_SCOPE \
  GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1 \
  LAKE_NO_CACHE=true LAKE_ARTIFACT_CACHE=false GIT_TERMINAL_PROMPT=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
if [ "$(uname -s)" = Darwin ]; then export LC_ALL=en_US.UTF-8; fi

die() {
  echo "FAIL $*" >&2
  exit 1
}

sha() { "$PYTHON" -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$1"; }

# must_fail CODE TEXT COMMAND...  The command must end with CODE and print TEXT.
must_fail() {
  local code=$1 text=$2 status=0 output
  shift 2
  output=$("$@" 2>&1) || status=$?
  if [ "$status" != "$code" ] || [[ "$output" != *"$text"* ]]; then
    printf '%s\n' "$output" | tail -n 20 >&2
    die "expected exit $code and '$text', got exit $status from: $*"
  fi
  echo "REJECTED as expected, exit $status: $text"
}

# Scratch directories belong to a single run. Never delete an existing path.
new_dir() {
  mkdir "$SCRATCH/$1" || die "use a fresh LEAN_SCRATCH"
}

no_compiled_files() {
  local found
  found=$(find "$HERE" \( -path "$REPORTS" -o -path "$SCRATCH" \) -prune -o \
    \( -name .lake -o -name build -o -name '*.olean' -o -name '*.olean.*' -o -name '*.ilean' -o -name '*.ir' \
    -o -name '*.ir.sig' -o -name '*.trace' -o -name '*.o' -o -name '*.a' -o -name '*.so' -o -name '*.dylib' \) \
    -print -prune)
  if [ -n "$found" ]; then
    printf '%s\n' "$found" >&2
    die "compiled files are present. Use a new copy of the package. This script does not delete them"
  fi
  echo "NO COMPILED FILES $1"
}

need_build() {
  [ -f "$LIB/Ruler170/Attainment.olean" ] || die "run the phases prepare and build first"
  cd "$HERE"
}

# LEAN_PATH of the package without its own library, so that a copy can be used instead.
dependency_path() {
  local all entry out=''
  all=$(cd "$HERE" && lake env printenv LEAN_PATH)
  while IFS= read -r entry; do
    case "$entry" in
    "$LIB" | ./.lake/build/lib/lean | .lake/build/lib/lean | '') ;;
    /*) out=${out:+$out:}$entry ;;
    *) out=${out:+$out:}$HERE/${entry#./} ;;
    esac
  done <<<"${all//:/$'\n'}"
  [[ "$out" == *mathlib* ]] || die "no Mathlib in LEAN_PATH"
  echo "$out"
}

phase_clean() {
  [ ! -e "$HERE/recovered" ] || die "recovered/ is present. Use a new copy of the package"
  test ! -e "$HERE/.lake" || die ".lake already exists"
  no_compiled_files "before anything is generated or installed"
}

phase_sources() {
  cd "$HERE"
  "$PYTHON" -B checks/inventory.py .
  "$PYTHON" -B tools/recover.py
  no_compiled_files "immediately after the sources are generated"
  "$PYTHON" -B checks/inventory.py .
  "$PYTHON" -B checks/compare.py text .
  echo "SOURCES PASS"
}

phase_scan() { "$PYTHON" -B "$HERE/checks/scan.py" "$HERE"; }

phase_prepare() {
  cd "$HERE"
  [ -d recovered ] || die "run the phase sources first"
  no_compiled_files "before the dependencies are installed"
  local version prefix tool cache
  version=$(lean --version)
  echo "$version"
  lake --version
  [[ "$version" == *"version $LEAN_VERSION,"* && "$version" == *"$LEAN_COMMIT"* ]] || die "another Lean version"
  prefix=$(lean --print-prefix)
  for tool in lean lake leanchecker leanexport nanoda_bin; do
    [ -x "$prefix/bin/$tool" ] || die "the toolchain has no $tool"
    echo "TOOL $tool $(sha "$prefix/bin/$tool")"
  done
  cache=$SCRATCH/mathlib-cache
  new_dir mathlib-cache
  export MATHLIB_CACHE_DIR=$cache
  echo "MATHLIB CACHE files present before the download: $(find "$cache" -name '*.ltar' | wc -l | tr -d ' ')"
  lake exe cache get
  test -n "$(find "$cache" -type f -name '*.ltar' -print -quit)" || die "empty Mathlib download"
  echo "MATHLIB CACHE origin $(sed -n 's/^def publicCacheEndpoint : String := "\(.*\)"$/\1/p' \
    "$PACKAGES/mathlib/Cache/Infra.lean"), files after the download: $(find "$cache" -name '*.ltar' | wc -l | tr -d ' ')"
  "$PYTHON" -B checks/packages.py .
  "$PYTHON" -B checks/compare.py text . "$PACKAGES/formal_conjectures"
  "$PYTHON" -B checks/inventory.py .
  test ! -e "$HERE/.lake/build" || die "the package is already compiled"
  echo "PREPARE PASS"
}

phase_build() {
  cd "$HERE"
  [ -d "$PACKAGES/mathlib/.lake/build" ] || die "run the phase prepare first"
  [ ! -e "$HERE/.lake/build" ] || die "the package is already compiled. This phase needs a new copy"
  "$PYTHON" -B checks/inventory.py .
  test ! -e "$HERE/.lake/build" || die "compiled package before build"
  lake --no-ansi build 2>&1 | tee "$SCRATCH/build.txt"
  "$PYTHON" -B checks/packages.py . --built "$SCRATCH/build.txt"
  # Nothing is left to compile.
  lake --no-ansi --no-build build >"$SCRATCH/closed.txt" 2>&1 || die "lake build is not complete"
  tail -n 1 "$SCRATCH/closed.txt"
  "$PYTHON" -B checks/packages.py .
  echo "BUILD PASS"
}

phase_axioms() {
  need_build
  local work=$SCRATCH/graph
  new_dir graph
  lake env lean checks/Show.lean | tee "$work/Show.txt"
  diff checks/Show.expected "$work/Show.txt" || die "the printed statements or axioms changed"
  echo "STATEMENTS PASS equal to checks/Show.expected"
  lake env lean --run checks/ReadPairs.lean | tee "$work/pairs.txt"
  diff checks/ReadPairs.expected "$work/pairs.txt" || die "the rational readout changed"
  test "$(awk 'END {print NR}' "$work/pairs.txt")" = 770 || die "incomplete rational readout"
  echo "READ PAIRS PASS 318 states and 452 individual readings"
  lake env lean --run checks/Audit.lean graph checks "$work"
  "$PYTHON" -B checks/audit.py graph checks "$work" "$REPORTS"
}

# lean_file DIR LEAN_PATH FILE [OUTPUT]  Compile DIR/src/FILE outside the package.
lean_file() {
  local dir=$1 path=$2 file=$3
  mkdir -p "$dir/lib/$(dirname "$file")"
  (cd "$dir/src" && LEAN_PATH=$path lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$dir/lib/${file%.lean}.olean" "$file")
}

# The original question, from the fetched checkout and identical to upstream/170.lean.txt.
copy_question() {
  mkdir -p "$1/src/$(dirname "$QUESTION")"
  cp "$PACKAGES/formal_conjectures/$QUESTION.lean" "$1/src/$QUESTION.lean"
  cmp "$HERE/upstream/170.lean.txt" "$1/src/$QUESTION.lean"
}

phase_statement() {
  need_build
  local work=$SCRATCH/statement deps
  new_dir statement
  deps=$(dependency_path)
  copy_question "$work"
  lean_file "$work" "$deps" "$QUESTION.lean" 2>&1 | tee "$work/Question.log"
  cp checks/OfficialCheck.lean checks/AlteredCheck.lean "$work/src/"
  lean_file "$work" "$work/lib:$deps" OfficialCheck.lean 2>&1 | tee "$work/OfficialCheck.log"
  if lean_file "$work" "$work/lib:$deps" AlteredCheck.lean >"$work/AlteredCheck.log" 2>&1; then
    die "the altered statements were accepted"
  fi
  cat "$work/AlteredCheck.log"
  "$PYTHON" -B checks/compare.py identities "$work"
}

# The constants that `lake comparator` of Lean 4.36.0 reads from each export.
comparator_targets() {
  "$PYTHON" -c 'import json, sys
c = json.load(open(sys.argv[1], encoding="utf-8"))
nat = "add sub mul pow gcd div mod beq ble land lor xor shiftLeft shiftRight"
names = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] + c["theorem_names"] + c["permitted_axioms"]
names += ["Nat." + n for n in nat.split()]
names += "String.ofList Char.ofNat List eagerReduce Nat String String.mk Char".split()
names += "optParam autoParam semiOutParam outParam".split()
print("\n".join(names + c["definition_names"]))' "$HERE/checks/comparator.json"
}

phase_comparator() {
  need_build
  local work=$SCRATCH/comparator deps names targets=() name change message dir
  new_dir comparator
  deps=$(dependency_path)
  names=$(comparator_targets)
  while IFS= read -r name; do targets+=("$name"); done <<<"$names"
  copy_question "$work"
  lean_file "$work" "$deps" "$QUESTION.lean"
  LEAN_PATH=$work/lib:$deps leanexport "$QUESTION_MODULE" -- "${targets[@]}" >"$work/challenge.ndjson"
  lake env leanexport Ruler170.Limit -- "${targets[@]}" >"$work/solution.ndjson"
  # The pinned exporter has just written both files here, so no foreign build has to be
  # confined. The sandbox of this command needs Linux and bubblewrap.
  lake comparator --config checks/comparator.json --inadvisably-no-sandbox \
    --challenge-from-export "$work/challenge.ndjson" --solution-from-export "$work/solution.ndjson" 2>&1 |
    tee "$work/verdict.txt"
  for message in 'nanoda kernel accepts the solution' 'Lean default kernel accepts the solution' \
    'Your solution is okay!'; do
    grep -qxF "$message" "$work/verdict.txt" || die "expected verdict: $message"
  done
  for change in statement definition; do
    dir=$work/$change
    copy_question "$dir"
    "$PYTHON" -B checks/alter.py "$change" "$dir/src/$QUESTION.lean"
    lean_file "$dir" "$deps" "$QUESTION.lean" >"$dir/compile.log" 2>&1 || { cat "$dir/compile.log"; die "$change"; }
    LEAN_PATH=$dir/lib:$deps leanexport "$QUESTION_MODULE" -- "${targets[@]}" >"$dir/challenge.ndjson"
    case $change in
    statement) message="Challenge and solution theorem statement do not match: 'Erdos170.erdos170'" ;;
    # The first difference found may be the definition or its first use, PerfectRulersLengthN.
    definition) message="Const does not match between challenge and target 'Erdos170.PerfectRuler" ;;
    esac
    must_fail 1 "$message" lake comparator --config checks/comparator.json --inadvisably-no-sandbox \
      --challenge-from-export "$dir/challenge.ndjson" --solution-from-export "$work/solution.ndjson"
  done
  rm -f -- "$work"/*.ndjson "$work"/*/*.ndjson
  echo "COMPARATOR PASS 3 theorems and 1 answer, 2 altered originals rejected"
}

phase_leanchecker() {
  need_build
  local modules=() name
  while IFS= read -r name; do modules+=("$name"); done <checks/modules.txt
  # One process for each module. With several modules in one process, the 4.36.0 program
  # can stop with a segmentation fault: findOLean keeps a name that lies in a file already
  # unmapped after the first module.
  : >"$SCRATCH/leanchecker.txt"
  for name in "${modules[@]}"; do
    echo "COMMAND lake env leanchecker -v $name"
    lake env leanchecker -v "$name" 2>&1 | tee -a "$SCRATCH/leanchecker.txt"
  done
  sed -n 's/^replaying //p' "$SCRATCH/leanchecker.txt" | LC_ALL=C sort >"$SCRATCH/replayed.txt"
  cmp "$SCRATCH/replayed.txt" checks/modules.txt || die "leanchecker did not replay exactly the modules listed"
  echo "LEANCHECKER PASS ${#modules[@]} modules, one process each"
}

phase_kernel() {
  need_build
  lake env lean --run checks/Audit.lean replay checks "$SCRATCH"
}

phase_nanoda() {
  local source=$SCRATCH/nanoda_lib
  [ ! -e "$source" ] || die "$source is present. Use another LEAN_SCRATCH to build again"
  git init -q "$source"
  git -C "$source" fetch -q --no-tags --depth=1 https://github.com/ammkrn/nanoda_lib.git "$NANODA_COMMIT"
  git -C "$source" -c advice.detachedHead=false checkout -q --detach "$NANODA_COMMIT"
  [ "$(git -C "$source" rev-parse HEAD)" = "$NANODA_COMMIT" ] || die "another revision of Nanoda"
  [ "$(sha "$source/Cargo.lock")" = "$NANODA_LOCK" ] || die "another Cargo.lock"
  (cd "$source" && cargo --version && rustc --version && cargo build --locked --release --jobs "${CARGO_JOBS:-1}")
  [ -z "$(git -C "$source" status --porcelain --untracked-files=no)" ] || die "the source of Nanoda changed"
  echo "NANODA BUILT $NANODA_COMMIT binary $(sha "$source/target/release/nanoda_bin")"
}

phase_external() {
  need_build
  local work=$SCRATCH/graph checker=${NANODA_BIN:-$SCRATCH/nanoda_lib/target/release/nanoda_bin}
  [ -f "$work/nodes.tsv" ] || die "run the phase axioms first"
  [ -x "$checker" ] || die "run the phase nanoda first, or set NANODA_BIN"
  local testdir=$SCRATCH/identity
  new_dir identity
  mkdir "$testdir/src"
  cat >"$testdir/src/Identity.lean" <<'LEAN'
module
prelude
public theorem kernelIdentity (P _Q : Prop) : P → P := fun p => p
LEAN
  lean_file "$testdir" '' Identity.lean
  LEAN_PATH="$testdir/lib" leanexport Identity -- kernelIdentity >"$testdir/Identity.ndjson"
  "$PYTHON" -B checks/identity.py "$testdir" "$checker"
  cp "$testdir/identity.log" "$REPORTS/P-to-P.txt"
  cp "$testdir/identity-wrong.log" "$REPORTS/P-to-Q.txt"
  lake env "$PYTHON" -B checks/audit.py export checks "$work" "$(lean --print-prefix)/bin/leanexport"
  "$PYTHON" -B checks/audit.py nanoda checks "$work" "$REPORTS" "$checker"
  rm -f -- "$work/main.ndjson"
}

# altered_package DIR LEAN_PATH CHANGE  A copy of the compiled package in which
# Ruler170/Attainment.lean is altered and compiled again.
altered_package() {
  local dir=$1 deps=$2
  mkdir -p "$dir/src/Ruler170"
  cp -R "$LIB" "$dir/lib"
  rm -f -- "$dir"/lib/Ruler170/Attainment.*
  cp Ruler170/Attainment.lean "$dir/src/Ruler170/"
  "$PYTHON" -B checks/alter.py "$3" "$dir/src/Ruler170/Attainment.lean"
  lean_file "$dir" "$dir/lib:$deps" Ruler170/Attainment.lean
}

phase_controls() {
  need_build
  local work=$SCRATCH/controls deps dir
  new_dir controls
  deps=$(dependency_path)

  echo "CONTROL unchanged copy, which the audit must accept"
  dir=$work/none
  altered_package "$dir" "$deps" none
  LEAN_PATH=$dir/lib:$deps lean checks/Show.lean >"$dir/Show.txt"
  cmp checks/Show.expected "$dir/Show.txt"
  LEAN_PATH=$dir/lib:$deps lean --run checks/Audit.lean graph checks "$dir" >"$dir/audit.txt"
  grep '^GRAPH PASS ' "$dir/audit.txt"

  echo "CONTROL Erdos170.erdos170.minimum removed from the source"
  dir=$work/removed
  altered_package "$dir" "$deps" removed
  must_fail 1 'missing declaration Erdos170.erdos170.minimum' \
    env LEAN_PATH="$dir/lib:$deps" lean --run checks/Audit.lean graph checks "$dir"
  must_fail 1 'Unknown constant `Erdos170.erdos170.minimum`' env LEAN_PATH="$dir/lib:$deps" lean checks/Show.lean

  echo "CONTROL the same name with a weaker statement"
  dir=$work/weakened
  altered_package "$dir" "$deps" weakened
  must_fail 1 'Type mismatch' env LEAN_PATH="$dir/lib:$deps" lean checks/Show.lean

  echo "CONTROL unfinished proof"
  dir=$work/unfinished
  altered_package "$dir" "$deps" unfinished
  must_fail 1 'disallowed axiom sorryAx' \
    env LEAN_PATH="$dir/lib:$deps" lean --run checks/Audit.lean graph checks "$dir"

  echo "CONTROL proof by an added axiom"
  dir=$work/assumed
  altered_package "$dir" "$deps" assumed
  must_fail 1 'local axiom Erdos170.shortcut' \
    env LEAN_PATH="$dir/lib:$deps" lean --run checks/Audit.lean graph checks "$dir"

  echo "CONTROL false theorem stored without a kernel check, which leanchecker must reject"
  dir=$work/planted
  mkdir -p "$dir/src"
  printf '%s\n' 'set_option debug.skipKernelTC true in' \
    'theorem planted : (0 : Nat) = 1 := by decide +kernel' >"$dir/src/Planted.lean"
  lean_file "$dir" '' Planted.lean
  must_fail 1 "while replaying declaration 'planted" env LEAN_PATH="$dir/lib" leanchecker -v Planted
  must_fail 1 "while replaying declaration 'planted" env LEAN_PATH="$dir/lib" leanchecker -v --fresh Planted

  echo "CONTROL missing width hypothesis in a profile theorem"
  dir=$work/width
  mkdir -p "$dir"
  cat >"$dir/Width.lean" <<'LEAN'
import Ruler170.Reduction
open MeasureTheory
section
variable {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
variable (width : 1-2*b < 2*a^2)
include p width in
example : SparseRulers.Feasible (Ruler170.Profile.measure a h) :=
  p.feasible width
end
example {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h) :
    SparseRulers.Feasible (Ruler170.Profile.measure a h) :=
  p.feasible
LEAN
  must_fail 1 '1 - 2 * b < 2 * a ^ 2 → SparseRulers.Feasible (Ruler170.Profile.measure a h)' \
    env LEAN_PATH="$LIB:$deps" lean "$dir/Width.lean"

  echo "CONTROL delete the global block hypothesis from the equation theorem"
  dir=$work/missing-block
  mkdir -p "$dir"
  cat >"$dir/MissingBlock.lean" <<'LEAN'
import Ruler170.Attainment
/-! Negative control for the analytic reduction. -/
open Ruler170.Stationary Erdos170
open scoped Topology
section
variable {h v p : ℝ → ℝ} (t : Tables h v p) (L : Ruler170.Branches.Certificate)
variable (B : Ruler170.Borel.BlockTests)
include t L B in
example : erdos170.answer = number ∧
    Filter.Tendsto (fun n => F n / √n) Filter.atTop (𝓝 number) ∧ (∃! c, Value c) :=
  erdos170.by_equations t L B
include t L in
example : erdos170.answer = number ∧
    Filter.Tendsto (fun n => F n / √n) Filter.atTop (𝓝 number) ∧ (∃! c, Value c) :=
  erdos170.by_equations t L
end
LEAN
  must_fail 1 'Ruler170.Borel.BlockTests →' \
    env LEAN_PATH="$LIB:$deps" lean "$dir/MissingBlock.lean"

  echo "CONTROL altered source manifest"
  dir=$work/digest
  mkdir -p "$dir"
  cp -R Ruler170 checks tools upstream Erdos170.lean lakefile.toml lake-manifest.json \
    lean-toolchain requirements.txt verify.sh "$dir/"
  "$PYTHON" -B checks/inventory.py "$dir"
  "$PYTHON" -B -c 'from pathlib import Path
import sys
p=Path(sys.argv[1])
rows=p.read_text().splitlines()
i, = (i for i,line in enumerate(rows) if line.endswith("  Ruler170/Profile.lean"))
rows[i]=("1" if rows[i][0]=="0" else "0")+rows[i][1:]
p.write_text("\n".join(rows)+"\n")' "$dir/checks/sources.sha256"
  must_fail 1 "INVENTORY FAIL changed file Ruler170/Profile.lean" \
    "$PYTHON" -B checks/inventory.py "$dir"

  echo "CONTROLS PASS 1 unchanged copy accepted, 8 alterations rejected for the expected reason"
}

phase_fresh() {
  need_build
  local root=${1:-}
  case " ${ROOTS[*]} " in
  *" $root "*) ;;
  *) die "usage: verify.sh fresh ROOT, with ROOT one of ${ROOTS[*]}" ;;
  esac
  export LEAN_NUM_THREADS=1
  echo "COMMAND lake env leanchecker -v --fresh $root"
  lake env leanchecker -v --fresh "$root" 2>&1 | tee "$SCRATCH/fresh-$root.txt"
  grep -qxF "replaying $root with --fresh" "$SCRATCH/fresh-$root.txt" || die "missing fresh replay"
  echo "FRESH PASS $root"
}

run() {
  local name=$1
  if [ "$name" = fresh ]; then name=fresh-${2:-}; fi
  "$PYTHON" -B "$HERE/checks/measure.py" "$REPORTS" "$name" bash "$HERE/verify.sh" --inner "$@"
}

case "${1:-}" in
clean | sources | scan | prepare | build | axioms | statement | comparator | leanchecker | kernel | nanoda | \
  external | controls | fresh)
  run "$@"
  ;;
summary)
  "$PYTHON" -B "$HERE/checks/summary.py" "$REPORTS"
  ;;
offline)
  for phase in clean sources scan; do run "$phase"; done
  ;;
all)
  for phase in clean sources scan prepare build axioms statement comparator leanchecker kernel nanoda external \
    controls; do
    run "$phase"
  done
  for root in "${ROOTS[@]}"; do run fresh "$root"; done
  "$PYTHON" -B "$HERE/checks/summary.py" "$REPORTS"
  ;;
--inner)
  mkdir -p "$SCRATCH"
  phase=$2
  shift 2
  "phase_$phase" "$@"
  if [ "$phase" = fresh ]; then phase="fresh-$1"; fi
  echo "END PASS $phase"
  ;;
*)
  sed -n '2,/^set -euo/p' "$HERE/verify.sh" | sed '$d; s/^# \{0,1\}//'
  exit 2
  ;;
esac
