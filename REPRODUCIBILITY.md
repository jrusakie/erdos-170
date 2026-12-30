# Reproducing the restricted sparse-ruler result

**Companion package 3.1.0, 27 December 2026.** The preprint and short note are dated 30 December 2026. The date of the manuscript is distinct from the date of the recorded verification runs. The source archive is identified by its contents. No public commit, CI run or referee decision is claimed for this edition. The output of a clean run names the actual input tree, even without Git. Its measurements and its digest of `SHA256SUMS` live outside the tree they describe.

Start with the [referee's guide](REFEREE.md). For a specific inference use the [claims table](CLAIMS.md). The three parts below have different purposes.

| Question | Test | Scope |
|---|---|---|
| Can one get the number in seconds? | `constant.py --digits 40` | An enclosure of the mass selected by the equations |
| What proves optimality among *all* feasible measures? | [Paper](paper/constant.pdf), short route, full numerical archive | Analytic proof with computed inequalities. Both the argument and its match to the programs need review |
| What did the kernels prove? | Clean Lean run | The exact [types and assumptions](lean/LEAN.md), including the unconditional limit, minimum, polynomial witness and seven signs, and the conditional analytic identification |

## Starting point

Use a fresh extraction in an ordinary local directory. Run from the directory containing this file. Keep every output directory, Python environment and redirected log outside it. Use a second pristine extraction for binding the report after Lean has generated sources. The arithmetic commands require the pristine tree, so run those first or use a separate copy. Run code only in an environment in which you would be willing to build the untrusted packages from source. Use an isolated machine or disposable user with no credentials.

```sh
set -euo pipefail
shasum -a 256 -c SHA256SUMS       # GNU alternative: sha256sum -c SHA256SUMS
python3 -IB checks/quintic.py
python3 -IB checks/regroup.py --check lean/checks/ReadPairs.expected
```

The first calculation reconstructs six polynomial inequalities and 48 coefficients. The second uses rational arithmetic to compare 318 states and 452 individual readings with a file also tested by Lean. It checks the handling of rounding boundaries. It does not derive the input enclosures. Neither command needs a third-party package.

### Environments

The recorded machine ran macOS 27.2.1 (Darwin 27.2.0 arm64), Apple M5 Pro, 24 GB, Apple Clang 21, Git 2.54.0, CPython 3.12.14 and Rust/Cargo 1.100.1. Use Bash, Git, a C11 compiler with 128-bit integer support, Python 3.12 and, for the kernels, the full release of Lean 4.36.0 plus Cargo. Avoid a checkout that rewrites newlines. The Python locks list the permitted wheel hashes. The local environments used uv 0.12.12 with the same locks. Here are equivalent commands using pip.

```sh
python3.12 -m venv ../numeric-env
python3.12 -m venv ../proof-env
num=$(cd ../numeric-env/bin && pwd)/python
export PYTHON=$(cd ../proof-env/bin && pwd)/python
"$num" -m pip install --no-cache-dir --require-hashes --only-binary=:all: -r certificates/requirements.txt
"$PYTHON" -m pip install --no-cache-dir --require-hashes --only-binary=:all: -r lean/requirements.txt
"$num" -m pip check
"$PYTHON" -m pip check
export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 CARGO_BUILD_JOBS=1
```

* [Arithmetic lock](certificates/requirements.txt) pins NumPy 2.5.5, SciPy 1.18.1, python-flint 0.9.0, Numba 0.68.1, llvmlite 0.50.0 and mpmath 1.3.0. The local FLINT version was 3.6.0.
* [Proof and PDF lock](lean/requirements.txt) pins cffi 2.1.1, charset-normalizer 3.5.3, cryptography 51.0.1, pdfminer-six 20251230, pdfplumber 0.11.9, pillow 13.0.0, pycparser 3.12 and pypdfium2 5.16.1.

## Lean from a clean checkout

Put the real `bin` directory of [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) at the front of `PATH`. It must include `leanexport`, `leanchecker` and `nanoda_bin`. With an existing Elan installation one can use `export PATH="$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)/bin:$PATH"`. Check `lean --version` for commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Unset `NANODA_BIN`. Use an empty, private Cargo home and an installed Rust compiler. Allow space for a complete checkout of Mathlib, its objects, the downloads and two exports. Allow at least 20 GiB of working space beyond the tools and 12 GiB of available memory. Usage depends on the platform.

The [driver](ci/review.sh) takes three commands. The first creates a new run directory. The other two must use that same directory. The second runs `lake exe cache get` exactly once in the project.

```sh
bash ci/review.sh --sources . ../run
bash ci/review.sh --cache   . ../run
bash ci/review.sh --full    . ../run
```

1. **Sources.** Check exact manifest membership, modes in the computed Git tree, absence of `.lake` and compiled objects, the inventory and the upstream text. Extract and hash the 50 printed listings, port the 25 selected modules and check their individual hashes. Scan the result for unfinished proofs and trust shortcuts. The upstream challenge is kept as [text](lean/upstream/170.lean.txt) with its original three holes. It is never imported as a proof.
2. **Dependencies.** Fetch the eleven revisions below. Use only the [official Mathlib cache](https://cache.mathlib.org) for dependency artifacts in a new directory. No project build directory is allowed at this point. Check each Git HEAD, the pinned source of the question and the empty project build again.
3. **Project and statement.** Require every one of the 191 project modules to be built from source, zero project modules replayed by Lake and closure under a second `--no-build` query. Compile the imported Formal Conjectures code. Check transitive declaration dependencies, printed types, axioms and the exact definitions against a separate [specification](lean/checks/OfficialCheck.lean). Test four altered statements. Run `lake comparator` on fresh exports, including two deliberately wrong questions. The comparator runs with `--inadvisably-no-sandbox` and prints its own warning. The local isolation concerns paths and environment variables. It is not a security sandbox.
4. **Three distinct replay tests.** Invoke ordinary `leanchecker -v` once per module. Replay the selected dependency closure at trust zero with no imports and check a new export in the independent [Nanoda kernel](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). Compile Nanoda from that revision with `cargo build --locked --release`. Its Cargo.lock has SHA-256 `b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2`. Finally run the two official fresh replays below in separate processes, one at a time. These last two commands are already part of `--full`.
5. **Negative controls.** Require the right failure, including a wrong answer, a missing theorem, a removed assumption, a nonstandard axiom or placeholder, and an ill-typed export. Compare the good identity $P\to P$ with $P\to Q$. Alter both type and proof on ten selected declarations for each of the closure and external replays. The only permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`. A premise in the type of a theorem remains a premise.

```sh
# For identification only, inside lean/ at the end of the run
LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh Ruler170.Limit
LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh Ruler170.Attainment
```

### Reading a report

[The report reader](ci/report.py) checks the structure, log hashes, tool versions, exit status, ordering and content of the recorded phases. See `../run/reports/REPORT.md`, `report.json`, `environment.txt` and the separate logs. The last command here takes a *second*, untouched extraction. A successful read establishes consistency with those bytes. It neither authenticates a sender nor executes the kernels again.

```sh
"$PYTHON" -B ci/report.py check ../run/reports
"$PYTHON" -IB ci/report_controls.py ../run/reports
"$PYTHON" -B ci/report.py bind ../untouched ../run/reports
```

### Pinned revisions

The [Lake manifest](lean/lake-manifest.json) is compared to the installed checkouts before and after the build.

| Package | Git commit |
|---|---|
| [formal_conjectures](https://github.com/google-deepmind/formal-conjectures/tree/5f2098d5aa4410777edbbc2d49b5b8671eec7835) | `5f2098d5aa4410777edbbc2d49b5b8671eec7835` |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| [plausible](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| [aesop](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| [Qq](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| [batteries](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| [Cli](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) | `50810f72af7618bee62fe9800dc26e806c188703` |

## Numerical checks

For the isolated enclosure one can copy just [constant.py](constant.py) into an empty directory and install NumPy and python-flint. The [arithmetic driver](ci/arithmetic.py) makes this copy automatically. It also checks the 40- and 100-place transcripts against the manuscript, the comparison with prior work, six deliberate changes to the candidate or the claim, the polynomial bound and the signed-block readout. Use the short job first if deciding whether to reproduce the archive. If you have already decided to run the full job, it includes the short one.

```sh
M=1.5610178211032992034381358678503554035819193
"$num" -IB constant.py --digits 40 --claim "$M" 3.2e-43
"$num" -IB constant.py --digits 100 --claim "$M" 3.2e-43
"$num" -IB constant.py --controls
"$num" -Bu ci/arithmetic.py short ../numeric-short
"$num" -IB ci/recheck_arithmetic.py ../numeric-short/reports --controls
```

* The deliberately restricted four-step probe (`L1.arb.a5_1`, `L1.arb.tree`, `coreT4.filters` and `referee2.book`) checks 41 comparisons, using stored data elsewhere. It is a diagnostic.
* The separate [short reconstruction](checks/fast.py) stages 113 declared source and data files in a new directory, without the archived numerical conclusions. Run `"$num" -IB checks/fast.py --inputs` for the list and `"$num" -IB checks/fast.py --report ../record` to run its 18 stages alone. See the [map of the inequalities](CLAIMS.md) for what they establish. The check of a stored report can find omissions and damaged logs. To repeat the arithmetic, use `--report` with a new directory.
* The standalone mass calculation never sees the global optimization argument. The mass becomes the value of the limit only after the comparison with every feasible measure. A decimal overlap cannot establish this comparison.

## Full numerical archive

```sh
"$num" -Bu ci/arithmetic.py full ../numeric-full --jobs 1
"$num" -IB ci/recheck_arithmetic.py ../numeric-full/reports --controls
```

The strict validation inside that command is equivalent to the following three operations on independent new paths. Do not repeat them if the full driver already ran.

```sh
"$num" -B verify.py validate --full --clean --jobs 1 --memory 4600 --work ../long
"$num" -B verify.py controls --jobs 1 --memory 4600 --work ../negative
"$num" -B verify.py regenerate --resume --jobs 1 --memory 4600 --work ../long
```

`--clean` forbids resuming, limiting groups or selecting steps. Validation covers 163 steps and 527 checks in 14 groups. Regeneration reuses these freshly computed outputs and runs the remaining generators. The [independent archive reader](checks/audit_certificates.py) checks all 165 dependency digests, the comparison inputs, the actual 527 comparisons, the baseline and the reasons that 17 alterations fail. It rejects numerical discrepancies, including changes below a floating-point tolerance. Durations may differ only at identified positions. Changing machine or libraries can cause this strict comparison to fail. Investigate such differences before relying on the result.

The driver also packages the recomputed files that contain changed timings. The records can thus be reread on another machine alongside a clean source tree. Consult the [certificate index](certificates/INDEX.md), [individual certificates](certificates/CERTIFICATES.md) and [program notes](certificates/PROCEDURE.md) for targeted tests. Some of the historical diagnostic commands there deliberately use stored files or a subset of steps.

## Papers

Use [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0). Run the first command without `--offline` once if its bundle is unavailable locally. The script builds in a temporary directory, fixes the date and checks the final logs. There are 39 ASCII TeX files. [The PDF reader](paper/check_pdf.py) compares links with their intended pages, including the 839 entries of [the destination table](paper/anchors.tsv). Identical TeX input may produce different PDF bytes with different fonts or bundles.

```sh
bash paper/build.sh --offline ../typeset
"$PYTHON" -IB paper/check_pdf.py ../typeset
"$PYTHON" -IB paper/check_pdf.py
cmp paper/brief.pdf ../typeset/brief.pdf
cmp paper/constant.pdf ../typeset/constant.pdf
```

## Local trials and historical comparison

All rows here were measured locally on 27 December 2026. Wall times are in seconds. Peak memory is the maximum reported resident size of a process in MiB. [The detailed record](lean/RUNS.md) gives all phase times, RSS, individual fresh replay hashes, the summary failure and the ordinary replay retry. The full record of the final tree is separate to avoid hashing a file that contains its own hash.

| Trial | Built from source | Fresh root | Fresh seconds | Peak MiB | Exit | Qualification |
|---|---:|---|---:|---:|---:|---|
| First reduction | 44 | Ruler170.Limit | 1258.1 | 5667 | 0 | Development |
| First reduction | 44 | Ruler170.Attainment | 1286.1 | 5435 | 0 | Same build |
| Intermediate analytic | 173 | Ruler170.Limit | 871.9 | 7939 | 0 | Parser error after the phases |
| Intermediate analytic | 173 | Ruler170.Attainment | 913.9 | 7243 | 0 | Same build |
| Reviewed R2 | 27 | Short170 | 876.3 | 7656 | 0 | Ordinary phase resumed before fresh replay |

| Arithmetic trial | Wall s | Peak MiB | Result |
|---|---:|---:|---|
| Standalone, 40 places | 2.72 | 194 | Width at most $3.49\cdot 10^{-47}$ |
| Standalone, 100 places | 7.59 | 218 | Width at most $1.98\cdot 10^{-117}$ |
| Short route before final typesetting | 87.99 | 234 | 18 stages, followed by 7 record mutations |
| Clean numerical archive, one worker | 12988.60 | 2887 | All 163 steps, 14 groups, 527 checks |
| Controls | 571.89 | 655 | Positive baseline, 14 targeted mutations, 3 integrity attacks |
| Regeneration | 20.16 | 176 | 164 identical files, 205 differing only in 1,132 durations |

One safety change during the long trial affected only `certificates/driver/controls.py`, which is not a validation step. The new guard refuses a nonempty work directory. The old manifest was `fee96467795b499ea523799ae69cbfe4ec6c65f2d5f0188b7978412106a26efe`. A second reading under the new manifest verified that only this file differed and that every step, comparison and version matched. The actual controls used the guarded version. The short trial preceded a TeX pagination adjustment. The new short input digest appears below.

### Repeating the previous review

The [earlier public workflow](https://github.com/jrusakie/erdos-170/actions/runs/51707118165) ran against `784feb793d0736447f730d84f731a31fe9151aa0`, before the final paper change. [The difference](https://github.com/jrusakie/erdos-170/compare/784feb793d0736447f730d84f731a31fe9151aa0...c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac) is confined to the paper, its source and the inventory. The [EPAD review](https://erdosproblemaday.com/submission/frwc5c) concerned the later revision. With the new kit in the current directory and that exact tree in `../reviewed`, use the same three driver commands with `../reviewed` in place of `.` and `../old-run` in place of `../run`.

| Identity | Value |
|---|---|
| Reviewed R2 commit | `c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac` |
| Git tree, 408 files | `40bc742935203f19b3b448f053d61a6fbd55c071` |
| R2, 29 Short170 Lean sources | `331ab2eb5dc7fb6557482dc86584149593d68a34df5a8cff2a603d655cca96f3` |
| R2, all 110 Lean sources | `e085aa8973ac079102941e575cbca706be1a26ad4f5a860e1f113e3d184ea007` |

## Manual workflows

[Lean](.github/workflows/lean.yml) accepts a full `target_ref` commit SHA or defaults to the current revision. It reads a separate verification kit at the workflow revision, supports the reviewed Short170 layout and the current layout, and records both identities. [Arithmetic](.github/workflows/verify.yml) runs on the equation edition, with a choice of short or full. Each workflow uses Ubuntu 24.04, read-only contents permission, no persisted checkout credentials, no restored or saved GitHub build cache, and 90-day artifact retention requested. A failed job may have only partial logs. A missing success report is a failure.

The manual Linux [installer](ci/toolchain.sh) verifies Elan 4.5.0 and Lean 4.36.0 by SHA-256. The workflows pin checkout at `3d3c42e5aac5ba805825da76410c181273ba90b1` and upload-artifact at `cf430e030ddbb5b0abf93d22962f4752f3646cd9`. They were linted locally with actionlint 1.7.12. **No Linux or public CI result is asserted for this tree.** A hosted runner may need more free space than its default allocation. The time limits of 300 and 330 minutes are budgets, not measured runtimes.

## Source digests

A combined Lean digest is SHA-256 of the UTF-8 lines `hex_sha256  relative/path.lean` in sorted path order, with two spaces, LF and a final LF. Before source recovery the entire tree contains 171 Lean files, including five stand-alone checks. After recovery the 191 library modules consist of 166 shipped and 25 generated files. The [root manifest](SHA256SUMS) covers every distributed file except itself. The [run inventory](ci/facts.py) also rejects unexpected files and symbolic links. A ZIP digest is computed separately over the complete archive.

| Input | SHA-256 |
|---|---|
| All 171 Lean sources, paths from the repository root | `4a628b25c599f87698e53636380e78b847985df72795d8aaa7d43d30f27e562d` |
| Same files, paths from lean/ | `8aa104cc0584650548400ffa3cf8ba35cebba5bed6e10e244844efba888dac05` |
| 191 modules after recovery | `13a6a4726bc32c7196e7ed460a2735fdf8a4d2905102e73fdf2749f4b844cf33` |
| 113 short inputs | `13c3b420f87ba4e55888a3dcc9bb42e086af08eb882e0763ec041e11121053dd` |
| `lean/checks/sources.sha256` | `422e15adb8ad1ffd5161fcf82234bd4e6927cc82cf38374879e6f15a1483d05c` |
| `lean/checks/recovered.sha256` | `34744d4695733afb97d833ee273048d467fca975b39267cbbabee54e6ea81d0a` |
| `lean/checks/ReadPairs.expected` | `6154e351f7526da7d1956837807e1cd5e69bce837101f52512d8848256f7cafe` |
| `lean/upstream/170.lean.txt` | `83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011` |
| `lean/upstream/listings.sha256` | `b29167cebb1d819005b57e98453e02bfa194269e4f23d6401d437d8cdb9342aa` |
| `lean/lake-manifest.json` | `ea5a72e7a90e692d770b3e93dc3f2bef4c79307f5376cf47224652fd17c6a392` |
| `lean/requirements.txt` | `a51893314eea796fa382847df22d9968ca068630087b9829420299812ce87624` |
| `checks/candidates/hundred.json` | `6d11ea6edff2415e5e0ebfd64b996e847729d1e1f4513d349c7860b5e6763067` |
| `certificates/MANIFEST.json` | `d80baf6136692b2e7705ff44d18630c0944514fd17fbd09a1a66b3ae03ba06ec` |
| `certificates/requirements.txt` | `4ab04663ff73f759b71b0adda5e5752cfb9a55bf0b7cef80c4369d4ddcd54d60` |
| `constant.py` | `7cd36d70b82a4bdc82e801f8c4f3ca8cc06d0bb8d094af2a4761ffc4d9c9b30a` |
| `verify.py` | `0ed19ebffa765103e2059f82a6bdc889ee963016186231aa31d6b73228f95aa1` |
| `paper/brief.tex` | `32689769f95becb0bd1222c4bda362c0e3b8a5d1ff4654e69e138db23aed2454` |
| `paper/brief.pdf` | `2a7793d48849e51f064bdc65257ff355dca0bd2b42affb5f53d088cede611de2` |
| `paper/constant.tex` | `31107b72817611cd37c673c2b0a89e9c8045ec0b4448e0ccf2bb297f6f3e4a7f` |
| `paper/constant.pdf` | `05b99206520b5938272a03361c4bd7c5044b467714403f87999268ed48aa0340` |
