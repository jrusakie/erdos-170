# Reproducing the restricted sparse-ruler result

Theorem 1.1 determines the limit in Erdős problem 170 exactly and has a complete proof in Lean 4. Start with the [question](lean/upstream/170.lean.txt), the [formal answer](lean/Ruler170/FocusQuestion.lean#L70) and [the theorem giving the integral](lean/Ruler170/FocusDetermination.lean#L42). The [guide to the proof](REFEREE.md) and the [table of results and evidence](CLAIMS.md) locate each argument.

## Starting point

Use a fresh, complete source tree. Run the following in its root. Keep all environments, build products and reports **outside** the source tree. Use ordinary directories without colons in their paths, on a local file system that preserves file names, byte contents and modification times. Do not select Python optimization mode.

```sh
set -eu
python3.12 -IB review/source.py
python3.12 -IB checks/quintic.py
python3.12 -IB checks/regroup.py --check checks/candidates/ReadPairs.expected
```

The first command recomputes [the inventory](SHA256SUMS), checks its membership in both directions and checks the module graph and the pinned question. From a Git clone, `python3.12 -IB review/source.py "$(git rev-parse HEAD)"` also compares each file with its Git blob. For the identity of a particular release, use an independently obtained commit hash or source digest. The elementary calculation proves an upper bound. The block calculation uses the intervals stated in its output.

A successful source check prints `LEAN SOURCES OK 2789 70b5167f246e212f0d4261d10c477fa7f773d060ef12b1674d5d8f5b89182d1c`. This hashes the lines of `SHA256SUMS` for every `.lean` file, with paths in lexical order and a final line feed. Among these files, 2,749 form the mathematical project and 40 are review inputs, including deliberate negative tests. The project alone is identified by the separate `sources` field, which uses paths relative to `lean/` in module-name order. To compute the first digest independently after checking the whole inventory:

```sh
LC_ALL=C grep '\.lean$' SHA256SUMS | shasum -a 256
```

The manual [source comparison](.github/workflows/reproduce.yml) accepts a blank `target_ref` for the selected revision, or `c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac` for the [edition reviewed in frwc5c](https://erdosproblemaday.com/submission/frwc5c). The latter checks that edition’s `Short170` and `Ruler170` records with their own readers. This is an inventory check. The separate [full verification](.github/workflows/verify.yml) runs the proof stages on the candidate commit.


### Environments

The two Python environments separate the numerical packages from the PDF readers. Use CPython 3.12 with wheels for the host, a C11 compiler supporting 128-bit integers, Bash, Git, curl and a working Rust toolchain with Cargo. The numerical driver uses one thread per elementary library operation and schedules independent jobs in parallel. The verification of this edition runs on Linux x86-64 with four processors and 16 GB of memory, as described [below](#on-github). The Linux profile needs GNU time at `/usr/bin/time`, `/proc` including pressure accounting, and cgroup v2. A profile for Apple silicon is supplied as well. The expected digests of the project products were computed on Apple silicon with 24 GB of memory, and a build on either platform must reproduce them. Release binaries are specific to the platform. For a different host a compatible virtual machine is an option. Successful execution on every platform is not assumed.

```sh
python3.12 -m venv ../numeric-env
python3.12 -m venv ../document-env
num=$(cd ../numeric-env/bin && pwd)/python
doc=$(cd ../document-env/bin && pwd)/python
"$num" -m pip install --require-hashes --only-binary=:all: -r certificates/requirements.txt
"$doc" -m pip install --require-hashes --only-binary=:all: -r paper/requirements.txt
"$num" -m pip check
"$doc" -m pip check
```

The commands below use these shell variables in the same session. For an inspection of the prepared documents alone the second environment suffices. The two quick checks above use only the standard library. If a wheel or the named release is unavailable, choose a supported environment before continuing. A different package version gives a different experiment.

## Lean from a clean checkout

Before starting a long run, exercise the [process monitor](review/platform_probe.py) on the file system intended for the work area. The directory given below must already exist. The probe runs a short Python process twice, checks the recorded output, and requires rejection of a deliberate nonzero exit. The monitor needs 10 GiB of free space even for this test. Setup of the full project needs more space. The probe checks process supervision only. It does not check the compiler, the proof or the numerical results.

```sh
python3.12 -IB review/platform_probe.py --directory ..
```

Use the complete [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0) at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [toolchain file](lean/lean-toolchain) selects it with Elan. The directory given by `T` must contain `bin/lean`, `bin/leanchecker`, `bin/leanexport`, `bin/leantar`, `bin/lake` and the full standard library. The [macOS](review/spec/apple-tools.json) and [Linux](review/spec/linux-tools.json) tables give the required binary hashes.

The [release file digests](review/spec/distributions.json) identify the two official `.tar.zst` archives and the contents of `lib/lean`. The library digest is SHA-256 of the UTF-8 lines `<lowercase SHA-256>  <relative path>`, with two spaces, LF line endings and paths relative to `lib/lean` in lexicographic order. The setup checks all 15,554 files there, plus the five named executables. To compare an installed toolchain before launching the build, run

```sh
T=$(cd lean && lean --print-prefix)
"$num" -IB review/edition.py distribution --toolchain "$T"
```

The following carries out a **new verification**, including both numerical routes. Set `jobs` to a suitable number of logical CPUs. The memory parameter is the numerical scheduler's budget in MB. It is not a bound on total machine memory. Allow space for the toolchain and downloads in addition to the work area. Setup requires 36 GiB free before preparing the proof. Large exports and the checks of their dependency closures require substantial memory. The root replay is one long process. The work can take many hours.

```sh
T=$(cd lean && lean --print-prefix)
work="$(cd .. && pwd)/verification-170"
jobs=8
test ! -e "$work"
"$num" -IBu review/run.py all --work "$work" --toolchain "$T" \
    --document-python "$doc" --jobs "$jobs" --memory 8000
"$num" -IB review/audit.py --folder "$work/packs" --stage close
```

The last command checks the five local records. The same calculation can be done **in stages** by replacing `all` with `lean`, `independent`, `arithmetic`, `fresh` and `close`, in that order, using the same options and directory. The `arithmetic` stage has no dependency on `lean`. Every stage requires unused output paths and validates the previous records it consumes. With a Git checkout, supplying `--commit "$(git rev-parse HEAD)"` consistently to both programs also binds every record to the source commit. The workflow adds its run identifier. Do not mix records across builds.

The `independent` stage includes the check of [review/Article.lean](review/Article.lean). To repeat it alone on the project compiled in that run, choose a new directory:

```sh
"$num" -IBu review/article.py --work ../article-170 --toolchain "$T" --jobs "$jobs" \
    --project "$work/proof/project" --vendor "$work/proof/vendor" \
    --nanoda "$work/kernel/target/release/nanoda_bin"
```

### On GitHub

The [workflow](.github/workflows/verify.yml) runs the same five stages on standard GitHub-hosted runners with four processors and 16 GB of memory. It uses no secret and no private input. To repeat the complete verification in another account, fork the repository, enable Actions in the fork and run the workflow *Verify Erdős 170* on the chosen branch. Each job fits in the six-hour limit of these runners. Every record names the commit and the run in which it was computed. Only the final attestation of each record is restricted to this repository.

### Source of the dependencies

* [The build plan](review/spec/plan.json) lists the project sources and their order. The root is `Ruler170.WeightLimit`. The fixed build constructs the import environment itself. The Lake manifest has no remote package declarations. A bare `lake build` does not prepare that environment.
* [The archive list](review/spec/ltars.json.gz) identifies 9,117 external dependency archives from the [Mathlib cache](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Cache/README.md). Each compressed input is checked before unpacking. [The dependency inventory](review/spec/vendor.json.gz) fixes all 45,585 extracted files. This is a build from source of this project's 2,749 modules, using precompiled external libraries. [The comparison table](review/spec/objects.json.gz) contains hashes of the 13,745 expected project products. It supplies no object files.
* [The Nanoda builder](review/nanoda.py) reads commit [7aa17cf6](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). It checks every source digest, including `Cargo.lock`, and invokes Cargo with `--locked --release`. The checker is rebuilt for the run and its binary digest is recorded.
* For disconnected computation, download the dependency archives beforehand with `"$num" -IB review/edition.py fetch --cache ../dependencies`. Have the indicated Nanoda Git revision locally and populate Cargo's cache for its lock file. Add `--offline --cache ../dependencies --nanoda-source ../nanoda_lib` to the run command. All archive, tool, source and output checks remain in force.

See [the provenance of the Lean sources](lean/NOTICE.md) for the printed listings and ports. The [upstream text](lean/upstream/170.lean.txt) is reference data. It is never imported as a proof. The project includes statements in older formulations for comparison. Consult [the entry point for the integral answer](lean/Ruler170/FocusQuestion.lean#L70).

## Numerical checks

For an isolated test run [constant.py](constant.py) with just NumPy and python-flint. It finds and bounds the stationary solution. Theorem 1.1 identifies it with the limit. The following commands include checks of the individual decimal enclosures, changes to inputs and claims, the earlier bounds and the short independent numerical route.

```sh
"$num" -IB constant.py --digits 40
"$num" -IB review/numerals.py > ../numeric-transcripts.json
"$num" -IB checks/fast.py --inputs
"$num" -IB checks/fast.py --report ../short-record
"$num" -IB checks/fast.py --check-report ../short-record
"$num" -IB checks/fast_controls.py ../short-record
```

The short route stages 113 declared inputs without precomputed numerical conclusions. Its 18 tests include rational and ball calculations, integer localization and the printed precision and assembly estimates. Seven mutations test the reader of the short record. The full verification includes these calculations. Rereading a record cannot replace running the underlying computations.

## Comparing two numerical searches

Appendix M gives the input for the independent 100-place test in [hundred.json](checks/candidates/hundred.json). The rational verification of that file is independent of the search that produced it. To try the search again, choose a new output path and run

```sh
"$num" -IB checks/make_precision.py ../new-trial.json
"$num" -IB checks/compare_precision.py ../new-trial.json
```

Different linear algebra libraries can produce different trial coefficients. The [comparison](checks/compare_precision.py) checks each file separately with the original residual bounds and all five negative controls. On a common partition it then verifies the polynomial expansion of the residual, the transposition identity and the change in the corrected mass by exact integration. Two calculations of the Chebyshev coefficient norms must agree. Finally, it enlarges each corrected mass by the error bound from Appendix M and checks that the resulting intervals give the same 100 decimal places of both $c$ and $c^2$.

This optional comparison requires the same knots. If the partitions differ, `checks/precision.py --data ../new-trial.json --controls` still tests the proposed file on its own. A rejected trial cannot be used. The fixed file is never overwritten. This separate search is outside the two generators and the 367 derived outputs of the long calculation.

## Full numerical archive

To run the long calculation and the short route on their own, choose a new destination. If you have already run `review/run.py all`, the records are in `"$work/number"`.

```sh
"$num" -IBu review/arithmetic.py full --work ../numeric-full --jobs 8 --memory 8000
"$num" -IB review/arithmetic.py recheck --work ../numeric-full
```

Inside the full calculation the following operations have distinct purposes. See [the certificate index](certificates/INDEX.md), [individual certificates](certificates/CERTIFICATES.md) and [program notes](certificates/PROCEDURE.md).

1. `verify.py validate --full --clean` executes 163 steps and tests 527 comparisons in 14 groups. No validation step is restored. The two input files of the long calculation are fixed here.
2. `verify.py regenerate --resume` reuses **only the new validation just computed** and runs the two generators. Both generated inputs must match byte for byte. Every other one of the 367 outputs must match, allowing changes exclusively in [specified timing fields](certificates/driver/timing.py). A numerical difference, however small, fails this test.
3. `verify.py controls` requires the positive baseline and 17 rejections for their intended reasons. [The archive reader](checks/audit_certificates.py) checks the operands, dependencies, declared checks and nine corruptions of the reports. The separate [arithmetical checks](arithmetic170/) include integer and interval matrix estimates, piecewise profiles, the joints between pieces, extrema, directed bounds and the transcription of the two polynomial witnesses.
4. The record carries the changed timing-bearing files, detailed arithmetic traces, independent results and short-route transcripts. The reader reconstructs the evidence against the complete source tree. It repeats the checks in [`recheck`](review/arithmetic.py) and identifies the computations that produced the supplied records. A hash identifies a record. Running the commands repeats the calculation.

In particular, distinguish [the fixed input](checks/candidates/fixed/refaudit/approx.json) used in the shorter checks and the Lean transcription from [the generated input](certificates/data/refaudit/approx.json) of the longer calculation. Each is tested with its own polynomial estimates. The uniqueness argument concerns the exact solution in the common window. The relation between the two data sets is described in Appendix A. A failure to reproduce a file or a bound calls for inspection of that calculation before its result is used.

## Papers

[The build script](paper/build.sh) uses [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) and a fixed UTC date. The first compilation needs its TeX bundle. Add `--offline` before the output path once that bundle is available locally.

```sh
bash paper/build.sh ../typeset
"$doc" -IB paper/check_pdf.py ../typeset
"$doc" -IB review/documents.py
cmp paper/brief.pdf ../typeset/brief.pdf
cmp paper/constant.pdf ../typeset/constant.pdf
```

The checks include the page of each [label](paper/anchors.tsv), links, bookmarks, printed listings and the ported sources. The byte comparisons additionally test the typesetting environment. Fonts and bundles may affect PDF bytes. The [source inventory](SHA256SUMS) covers the distributed files.

## Published records

For commands to authenticate and read the five records from the same GitHub run, see [review/README.md](review/README.md). The instructions above repeat the computations from source.

## Source archives

Run `python3.12 -IB review/packages.py --output ../archives` from the complete tree of the release tag `certificate-v4.2.0`. To check a Git revision as well, add `--commit "$(git rev-parse HEAD)"`. This writes two ZIP files with ordered entries, fixed dates and normalized file modes. Compare `PACKAGES.sha256` with the external digests for the published archives. A different compression library can change a ZIP digest even when all extracted file digests agree. Each archive contains its own `SHA256SUMS`. The full archive includes the complete source inventory. In the shorter one, [READER.md](READER.md) gives the entry points and limitations. The selected project sources are the import closure of the modules named in [the seven-digit check](review/seven.py). The extra Lean file in the reader archive is a review utility covered by the [attribution notice](lean/NOTICE.md).
