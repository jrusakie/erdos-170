# Short170 · An exact series for the restricted sparse-ruler constant

The [eight-page paper](paper/direct.pdf) gives the answer on page 1. Its first six pages prove the signed binary series, with an absolute error at most $5/(8\cdot 2^n)$ after $n$ terms. Any requested accuracy uses one finite integer array problem whose size is known in advance. The resulting calculation is exceptionally large.

The main Lean theorem is [`Erdos170.erdos170`](Short170.lean#L30). Also inspect [the explicit series and remainder](Short170.lean#L65), [the rational infimum](Short170.lean#L57) and [the separate existence and bounds theorem](Short170.lean#L44). The series depends on earlier mathematical ideas. This project has no dependency on the anonymous Lean listings, PDF extraction, Sage, a numerical approximation or an open conjecture stub.

[Guía en castellano](GUIA.md) · [Evidence by claim](EVIDENCE.md) · [Provenance and licenses](NOTICE.md) · [Draft for a contributor](SUBMISSION-DRAFT.md) · [TeX source](paper/direct.tex)

## 1. Inspect before building

Use a fresh extraction. From the directory containing this file run

```sh
python3 -B checks/records.py
```

This offline check uses only the Python standard library. It checks the [manifest](SHA256SUMS), all [30 build inputs](checks/sources.sha256), [223 declaration locations](checks/lines.tsv), statement text, saved build and replay results, and the optional integer test from page 7. Expect `RECORDS PASS` and exit code zero. It checks consistency of the records. An external copy of the archive digest is needed for provenance. A live check is described below.

For a direct source review, compare the [unaltered Google question](reference/170.lean.txt) with [Model](Short170/Model.lean) and [the solution](Short170.lean). The finite definitions from `open scoped Topology` through `F` match the upstream bytes. The solution uses a noncomputable real defined by a proved convergent series, fills both proofs and keeps the Google types and metadata. The upstream `sorry` declarations occur only in a reference text outside the build. The solution imports the utility module. The solution does not import the upstream problem file.

- [Algorithm](Short170/Algorithm.lean) defines the integer coefficients. [Arithmetic](Short170/Arithmetic.lean) also gives the finite product formula. Read the bodies before the proofs.
- [Minimum](Short170/Minimum.lean), [Scale](Short170/Scale.lean), [Product](Short170/Product.lean) and [Limit](Short170/Limit.lean) handle zero, restriction and convergence along all lengths.
- [DirectBound](Short170/DirectBound.lean) and [Floor](Short170/Floor.lean) give the lower estimate. [Transfer](Short170/Transfer.lean) uses [Eriksson's general theorem](AutocorrRulers/TowerProof.lean#L471). [Scores](Short170/Scores.lean), [Rational](Short170/Rational.lean) and [Envelope](Short170/Envelope.lean) give the reverse estimate. [Digits](Short170/Digits.lean) concludes.

## 2. Build the actual target

The recorded environment was macOS on arm64 with Python 3.12.16, Git, Elan shims, Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake 5.0.0-src+611c117. Use a matching release toolchain including `leanexport`. Have a C toolchain available. Use a clean shell, the supplied [toolchain](lean-toolchain), [manifest](lake-manifest.json) and [Lake project](lakefile.toml). The complete package list is in [fetch.log](evidence/fetch.log). Avoid `lake update`. The audit requires the exact pinned revisions.

```sh
set -eu
export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH LEAN_SYSROOT LEAN_SRC_PATH ELAN_TOOLCHAIN LAKE_OVERRIDE_URLS LAKE_PACKAGES_DIR
export LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_ABORT_ON_PANIC=1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
export PYTHONDONTWRITEBYTECODE=1
lean --version
lake --version
```

Choose one source route in the fresh project.

**Public checkouts.** With network access, the following obtains the revisions from their recorded public URLs and prepares library caches.

```sh
python3 -B checks/fetch.py .
lake exe cache get Mathlib
lake build +FormalConjecturesUtil
```

**Local reproduction.** In the recorded run `PACKAGES` was the absolute path of a matching `.lake/packages` cache. The donor had the exact Git commits listed above. The helper creates fresh detached checkouts and copies dependency outputs. Only the relevant utility trees are copied for Google. There are no solution objects in that copy. The recorded cache omitted C artifacts for the utilities. We used `FC_IR`, a separate local checkout of the same official package with matching traces and C outputs. The following is the sequence that worked with those donors.

```sh
python3 -B checks/fetch.py . "$PACKAGES"
python3 -B checks/ir.py . "$FC_IR"
lake --no-build build +FormalConjecturesUtil
```

When a complete donor is available, omit `ir.py` and let `lake build +FormalConjecturesUtil` assemble any missing artifacts. The plus sign selects the imported module. A preliminary check on the whole utility library also selected unrelated tests and metadata absent from the donor. The actual module passed without rebuilding after [300 C pairs](evidence/ir.log) were matched. The test did not require a build of any Google problem.

**Both routes end with the same commands.**

```sh
lake build Short170
lake --no-build build Short170
```

See [fresh build](evidence/build.log) and [closure](evidence/closed.log). All 27 modules were built from source. The 18,905 Lake jobs count includes the pre-existing dependency cache. Locally this took about 265 seconds on one Lean thread. Allow several GiB for Lean and enough disk for the toolchain and a full mathlib cache. The new project outputs occupied 128 MiB and the audit directory about 828 MiB. The public route from an empty network cache has not been tested end to end.

## 3. Run the independent checker and the full audit

Use [Nanoda 0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). We used the unmodified Git archive of that commit, Cargo and rustc 1.100.1, a local crate cache and its locked dependencies. [Build information](evidence/nanoda-build-extract.log) records the local binary digest. A debug symbol stripping warning from `rust-objcopy` did not prevent the build. The corresponding public checkout commands, run from the project directory, are

```sh
W="$(mktemp -d "$PWD/../short170-check.XXXXXXXX")"
git init -q "$W/nanoda"
git -C "$W/nanoda" fetch --no-tags --depth=1 https://github.com/ammkrn/nanoda_lib.git 7aa17cf6d5aca6a298db935f5a317076db2d1e25
git -C "$W/nanoda" checkout -q --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
test "$(git -C "$W/nanoda" rev-parse HEAD)" = 7aa17cf6d5aca6a298db935f5a317076db2d1e25
python3 -c 'import hashlib,pathlib,sys; sys.exit(hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest() != "b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2")' "$W/nanoda/Cargo.lock"
cargo build --manifest-path "$W/nanoda/Cargo.toml" --locked --release --jobs 1
BIN="$W/nanoda/target/release/nanoda_bin"
```

Alternatively set `BIN` to the absolute path of an existing matching build and `W` to a fresh directory outside the project. Verify the origin of the executable. The script records its digest, which may depend on the platform. Run the following four phases in order. Each must independently exit zero.

```sh
python3 -B -u checks/verify.py "$W/run" --phase seal
python3 -B -u checks/verify.py "$W/run" --phase compare
python3 -B -u checks/verify.py "$W/run" --phase kernel
python3 -B -u checks/verify.py "$W/run" --phase external --nanoda "$BIN"
```

The run directory must be absent at the start. In each phase require `CHECK PASS` followed by the phase name. `--project DIR` selects a separately assembled tree with identical Lean sources and build configuration, as in the local test. Without this option the project containing the checker is used. Use a new run directory after any source change. No bundled build object or graph is used by these commands.

1. [Seal](evidence/seal.log) checks the source inventory, the hash of the official file in its checkout, the toolchain, all Git revisions, absence of the compiled open question and all 81 assembled object parts. Subsequent phases recompute the seal.
2. [Comparison](evidence/compare.log) rebuilds the specification in a separate namespace and checks nine definitional identities. [OfficialCheck](checks/OfficialCheck.lean) abstracts the answer constant from the actual elaborated type. [AlteredCheck](checks/AlteredCheck.lean.in) must fail for all four independent changes. These comparisons are external checks of intent. Their declarations are outside the solution.
3. [Kernel](evidence/kernel.log) requires both negative processes and replays the dependency closure of all 1,044 local logical declarations. [Replay](checks/Replay.lean) starts a new kernel environment with trust zero and no imports. It compares declaration kinds, types, universe parameters and available bodies after regeneration. The single compiler-generated `AutocorrRulers.FoldingAndPatching.runCarry._unsafe_rec` is excluded from the logical inventory. Any dependency on it would fail the graph traversal. [Graph checks](checks/graph.py) inspect paths in both directions. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
4. [External](evidence/external.log) exports every local logical declaration and compares all names and kinds in the closure. An intact prefix of 4,307 declarations must pass. Replacing just the type or just the proof of its last theorem must fail. The unaltered full export must then pass. Compare the [printed types](evidence/audit/independent/main.pp). Underscores there stand for suppressed proof bodies in the printer. Nanoda checks the bodies in the export.

The full local closure contained 75,487 declarations, of which 75,151 were reachable from the main theorem and 75,282 from the expanded statement. The raw graphs and the 614,233,602-byte export are regenerated locally. The package carries their hashes and output records. Numeric thread identifiers in failure messages were replaced by `PID`. Both checkers use the same elaborated mathematics. They cannot establish that the written question was the intended one, certify the exporter independently, or decide the editorial criterion for an exact value.

## 4. Optional arithmetic and typesetting

Run `python3 -B checks/witness.py` to test page 7 separately. The direct finite arithmetic and the free comparison there are outside the 27-module proof. The separate Ruler170 package formalizes those bounds using a packed certificate. To build the [paper](paper/direct.pdf), use `tectonic --untrusted direct.tex` inside `paper/` with the required TeX resources available. The included PDF used cached resources.
