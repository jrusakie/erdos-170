# Reproduce the proof of Erdős 170

Run commands from the unpacked `Ruler170` directory in a POSIX shell. Keep work directories outside this tree. Use an unprivileged, disposable environment. Review the [pinned projects](PROVENANCE.md) and build scripts before running them. No step requires a private service, private repository, access token or submission to a website.

## 1. Inspect before building

```sh
set -eu
python3 -B verify_receipts.py
```

An independent file check on macOS is `shasum -a 256 -c SHA256SUMS`. On Linux use `sha256sum -c SHA256SUMS`. The top-level hash list covers every regular file except itself. The Python check rejects extra files and symbolic links. Keep newly generated files and caches outside the distributed tree. The hashes provide integrity relative to a trusted copy of the manifest. They are unsigned.

For a short reading, compare [the problem](upstream/170.lean.txt) with [the completed file](evidence/436/170.lean.txt). Inspect the [eight comparisons](evidence/436/reference/OfficialCheck.lean.txt) and [four mutations](evidence/436/reference/AlteredCheck.lean.txt). Read [the actual reported types](evidence/profiles/independent/main.pp). Nanoda suppresses proof bodies when printing, so its `_` in a display is a printing convention. It checks bodies in the export. The source and [axioms per root](evidence/profiles/roots-axioms.tsv) are the right places to inspect holes or hypotheses.

## 2. Prerequisites and inputs

The local runs used macOS on arm64, Python 3.12.16, Git, the two release toolchains below and a C toolchain for Lake. Put the Elan shims first on `PATH` so that `lean --print-prefix` follows each project. Install or provide both toolchains using your usual Lean installation. Do not update either Lake manifest.

| Edition | Lean commit | Mathlib commit |
|---|---|---|
| 4.24.0 | `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

The [4.24 revision list](evidence/424/prepare.log) and [4.36 revision list](evidence/436/prepare.log) include the transitive packages. The second uses the Google DeepMind commit `5f2098d5aa4410777edbbc2d49b5b8671eec7835`. The independent checker build used Cargo and rustc 1.100.1 with the project's committed lockfile. Only the PDF extractor needs `pdfplumber==0.11.9`. Python-FLINT is optional and appears only in Section 6 below.

To select a new work location and recover the sources once, run

```sh
W="$(mktemp -d "$PWD/../ruler-check.XXXXXXXX")"
python3 -B checks/recover.py upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf "$W/listings"
python3 -B verify_receipts.py --sources "$W/listings"
```

Keep the same shell and `W` for the following commands. The first step parses the printed columns of the 164-page AIRR manuscript. A match for the PDF hash, the printed checksums and the independent [list of 50 checksums](upstream/listings.sha256) is required. The result includes 39 Lean files with 6,475 lines. The second step regenerates all source files for all builds and compares their hashes to those actually recorded. It also checks the declaration names on all 868 indexed source lines across the four overlapping runs. See the [declaration index](evidence/locations.tsv) and the [page directory of the printed files](evidence/listing-pages.tsv). No Lean process is executed in this step. If an exact listing tree is already available, set `W` and point the `--sources` and `--listings` arguments to that tree instead. The verifier checks the same 50 digests. Nothing in a Sage listing is executed.

Plan for at least 15–20 GiB of workspace with tools and caches already installed, plus toolchains and any extra download caches. The four measured output trees occupied about 3.2 GiB, 8.4 GiB, 215 MiB and 559 MiB by directory accounting. Disk usage can vary with cloning and the dependency cache. A full export alone can exceed 400 MiB. A recent machine with 16–24 GiB of RAM is a reasonable starting point. Heavy branches are requested serially. The Lean commands set one worker and the Rust build and checker use one job or thread. Allow tens of minutes with caches and more for downloads. Timeouts fail closed. Use fresh destinations after a partial build.

## 3. Complete runs

The following commands select the pinned public sources. The setup step can fetch Git objects, Rust crates and Mathlib caches. See Section 4 for the local mirror options used in the recorded builds.

```sh
python3 -B -u verify.py tools "$W/tools"
python3 -B -u verify.py 424 "$W/424" --listings "$W/listings" --tools "$W/tools"
python3 -B -u verify.py 436 "$W/436" --listings "$W/listings" --tools "$W/tools"
python3 -B -u verify_profiles.py "$W/436" "$W/profiles" --tools "$W/tools"
python3 -B -u verify_dual.py "$W/436" "$W/dual" --tools "$W/tools"
```

The first proof build checks all original Lake targets plus `Ruler170`. It explicitly builds `PolynomialFormula` and `ExactConstant`. It checks the complete local module inventory and then uses `lake --no-build build ExactConstant SparseRulers Ruler170`. The native 4.36 edition generates a separate tree and calls Lean on every module in dependency order. Its top file imports the completed formal question, the digit proof, the attainment proof and the other additions. The extension adds a first stage rooted at `Profiles.All` and a final stage rooted at `Profiles.Phases`. It requires the already built 4.36 solution and verifies its assembly before use.

Locate the most important generated files here.

| Location under the work directory | Content |
|---|---|
| `424/project/exact-constant/PolynomialFormula.lean` | Original terminal theorem of v2dery |
| `424/project/Ruler170/Answer.lean` | Official target with the signed answer in the original environment |
| `436/solution/src/FormalConjectures/ErdosProblems/170.lean` | Completed native module with all three holes filled |
| `436/reference/src/` | Untouched external question and the separate comparisons |
| `profiles/src/Profiles/DirectFormula.lean` | Alternative proof and second proof of the official target |
| `profiles/src/Profiles/Phases.lean` | Principal-root obstruction with arbitrary phases |
| `dual/src/Capacity.lean` | Maximum span and the official gap-list conjecture |
| `{424,436,profiles,dual}/audit/` | Replay, graph, postulates, failures, export and independent check |

A successful run ends with `TOOLS PASS`, `CHECK PASS 424 Nanoda`, `CHECK PASS 436 Nanoda`, `PROFILE CHECK PASS` and `DUAL CHECK PASS` in their respective processes. Require each process to exit with code zero. In 4.36 also require `COMPARISON PASS 8 identities 4 external controls 4 changes`. Do not infer completion from an intermediate success line or from a pipeline's final command. The diagnostic option `--no-external` omits Nanoda and is insufficient for this protocol.

## 4. How the recorded runs were made

These are the phase-by-phase commands, as an alternative to Section 3. They require a new `W` and the recovered `W/listings` from Section 2. Set `MIRRORS` to a directory with Git repositories `lean4export` and `nanoda_lib` containing the pinned objects, and `PKG424` and `PKG436` to the two matching Lake `.lake/packages` directories. The 4.24 ProofWidgets mirror also needs its `v0.0.74` tag. Cargo may use a populated local cache or a verified local vendor directory. The environment used here already had a local Rust toolchain and the locked crates. Without these mirrors omit the corresponding options.

```sh
python3 -B -u verify.py tools "$W/tools" --mirrors "$MIRRORS"
python3 -B -u verify.py 424 "$W/424" --phase prepare --packages "$PKG424" --listings "$W/listings"
python3 -B -u verify.py 424 "$W/424" --phase build
python3 -B -u verify.py 424 "$W/424" --phase audit --tools "$W/tools"
python3 -B -u verify.py 436 "$W/436" --phase prepare --packages "$PKG436" --listings "$W/listings"
python3 -B -u verify.py 436 "$W/436" --phase build
python3 -B -u verify.py 436 "$W/436" --phase compare
python3 -B -u verify.py 436 "$W/436" --phase audit --tools "$W/tools"
python3 -B -u verify_profiles.py "$W/436" "$W/profiles" --phase core
python3 -B -u verify_profiles.py "$W/436" "$W/profiles" --phase finish
python3 -B -u verify_profiles.py "$W/436" "$W/profiles" --phase audit --tools "$W/tools"
python3 -B -u verify_dual.py "$W/436" "$W/dual" --phase build
python3 -B -u verify_dual.py "$W/436" "$W/dual" --phase audit --tools "$W/tools"
```

The two base builds began with empty solution directories. [fetch.py](fetch.py) checks revisions, takes fresh detached checkouts and copies dependency build outputs. For the official repository only the utilities and supporting math library are copied. Any precompiled instance of the question is rejected. In particular no previous proof project supplies a compiled solution. Trusted dependency caches are still a build input. In the network path the script instead requests Mathlib caches and builds the official utilities. We have not exercised a completely uncached network install of this combined kit.

The recorded 45-module extension was built cleanly before the three modules on phases were added. Its original single-stage driver wrote `assembly.sha256`. For the final run we copied those sources, logs and objects to a fresh directory, named that manifest `core.sha256`, checked all original bytes and keys, and ran `finish` and `audit`. The current `core` command writes `core.sha256` directly. The final replay and export include every module in both stages. The [core build excerpt](evidence/profiles/core-build.log) ends before the superseded audit. The [finish record](evidence/profiles/finish.log) and [combined audit](evidence/profiles/audit.log) cover the extension delivered here.

The [dual check](DUAL.md) uses the native build directly. It does not import the extension or the unproved Wikipedia file. The driver requires byte agreement with the pinned file for the definition block, the two arithmetic lemmas and the open proposition. It rejects four changed inputs and proves the precise negation. This separate run tests an additional consequence of the answer and is optional for the main proof.

## 5. What to check in the logs

1. **The question.** The clean reference build must report its three external holes. The generated bridge requires eight definitional equalities. A control and all three placeholders must contain `sorryAx`. In a separate file all four changes must fail at their own equalities. The comparison never enters a certified environment.
2. **The graph.** Every requested root must occur, and every local logical declaration is a start node. Check [the requested 4.24 names](checks/roots.tsv), [additional native names](checks/native-roots.tsv), [extension names](profiles/roots.tsv) and [dual names](dual/roots.tsv). Inspect the per-root and per-declaration postulates. The only omissions from the local inventory are the three compiler implementations `Packed.rev._unsafe_rec`, `Packed.ok._unsafe_rec` and `Packed.pairOK._unsafe_rec`. No checked dependency may reach an unsafe or partial constant. The [graph checker](checks/graph.py) tests required and forbidden dependencies, including the absence of the first proof and answer from `direct_formula`.
3. **The kernel.** An empty kernel with trust level zero must regenerate the declarations, including opaque proofs. A real theorem must be accepted under a new name. Replacing the type by `False` and the proof by `True.intro` must give `declTypeMismatch`. Separate missing-root and tainted-axiom processes must return 1 for the expected reason. Empty, truncated, nonzero, spurious and postulate-altered reports are rejected.
4. **The independent implementation.** Inspect `independent/main.ndjson` after a run. Verify identical name and declaration-kind inventories, success on a genuine prefix, rejection of both changes to `Ruler170.Example.packedRight` for the expected typing reason, and success on the entire export. The two deliberate negative Rust runs report a panic at a failed definitional equality check. A generic crash is insufficient. The printed headers are checked by name and order, including universe binders.
5. **The counts.** The four expected rows are in [README.md](README.md). [The final retained report](evidence/profiles/audit.log) includes the hash of the complete export. The bundle omits multi-hundred-megabyte graph and export files. Regenerate them locally. Byte order of generated objects, tool binaries, iteration order and timings can depend on the platform. Check source identities, names, axioms, control outcomes and declaration counts. Investigate discrepancies before accepting a new run.

The [4.24 replay](checks/Replay.lean) is adapted from Lean to call the kernel directly. A trial through the elaborator environment encountered private-name collisions and a missing nested recursor. The [native driver](checks/native_audit.py) uses the replay in Lean 4.36. The 4.24 exporter is backported by two API substitutions and a toolchain choice. The native exporter is the supplied `leanexport`. Nanoda's Rust source is unchanged. The local Rust build warned that debug-info stripping with `rust-objcopy` failed. The release executable built, passed the positive controls and rejected both mutations. Lean warnings include deprecated names and unused simplification arguments. Prior failures and repairs are discussed on pages 28–29 of the paper.

The second checker tests the export. Its agreement cannot authenticate the exporter, validate the human interpretation of the problem or certify the provenance of the inputs. The separate type comparison, inventories, source checks and kernel replay address different failure modes. Operating systems, toolchains, loaders, the scripts and the mapping between prose and Lean remain reviewable parts of the trust boundary.

## 6. Optional arithmetic and typesetting

The following three checks need only the Python standard library. The first reconstructs the proposal and compares its packed vector with Lean. The second checks the fourth moment of the two-cell example and detects removal of the final witness cell. The third independently integrates Taylor polynomials.

```sh
python3 -B checks/witness.py
python3 -B checks/small.py
python3 -B checks/three_modes.py
```

Appendix A and the supplementary analytic checks use `python-flint==0.9.0` with FLINT 3.6.0. Here `E` contains the printed Sage source data. The programs use exact arithmetic and Arb enclosures at 192 bits for transcendental evaluations. Read the accompanying analytic arguments as well. Sage itself was not run.

```sh
E="$W/listings/exact-constant"
python3 -B certificates/disks.py "$E/check-zero-disks.sage"
python3 -B certificates/linear.py "$E/check-linear-profile.sage"
python3 -B certificates/enclosure.py "$E/check-enclosure.sage"
```

[Arithmetic records](evidence/arithmetic/) are separate from the formal proof. To rebuild the paper with a populated TeX cache, use Tectonic 0.17.0, `SOURCE_DATE_EPOCH=1798156800`, and a fresh output directory.

```sh
mkdir "$W/typeset"
(cd manuscript && SOURCE_DATE_EPOCH=1798156800 tectonic --untrusted --only-cached --outdir "$W/typeset" rulers.tex)
```
