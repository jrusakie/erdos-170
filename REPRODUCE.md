# Reproducing review edition R1

Run commands in the directory containing `verify.py`. Use a new destination outside this directory for each run. Work on a case-sensitive file system or ordinary macOS. Review the scripts before running them. No step requires a GitHub account, a push, a CI workflow or a Sage installation.

## 1. Check the paper and the source offline

Use Python 3.12 with pdfplumber 0.11.9. The two small arithmetic checks use only the standard library. The manuscript PDF is supplied. Its source is `manuscript/rulers.tex`, built with Tectonic 0.17.0.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B quickcheck.py ../r170-source
```

On Linux the first command can be replaced by `sha256sum -c SHA256SUMS`. The script expects an empty destination name that does not exist. It checks the distribution, evaluates the Appendix A certificate by direct summation, checks the packed witness and circle inequalities, extracts all 50 files from the unmodified December manuscript, verifies their SHA-256 values and regenerates the source inventory of both editions. The resulting 55 and 48 source digests must match the clean assemblies. End marker `SOURCE CHECK PASS (not kernel replay)`. The native solution can now be read at `../r170-source/solution/src`. To start with a separately recovered tree or the November PDF, add `--listings PATH`. No code in a supplied PDF is run by this step.

## 2. Rebuild and replay

Use Git, elan with the two versions below available, the usual Lean toolchain dependencies and a working network for dependency retrieval. For the independent checker use Rust and Cargo. The local run used Python 3.12.16 on macOS arm64, Lean 4.24.0 and 4.36.0, Cargo and Rust 1.100.1. The installer does not install system utilities. Set up any missing prerequisites separately. In particular make sure `lean` on PATH is the elan proxy or resolves the toolchain selected by each project's lean-toolchain file.

```sh
elan toolchain install leanprover/lean4:v4.24.0
elan toolchain install leanprover/lean4:v4.36.0
python3 -B -u verify.py tools ../r170-tools
python3 -B -u verify.py 436 ../r170-436 --listings ../r170-source/listings --tools ../r170-tools
python3 -B -u verify.py 424 ../r170-424 --listings ../r170-source/listings --tools ../r170-tools
```

Each command must exit zero. The markers are `TOOLS PASS`, `CHECK PASS 436 Nanoda` and `CHECK PASS 424 Nanoda`. The 4.36 run must also report `COMPARISON PASS 8 identities 4 external controls 4 changes`. Inspect the logs for the two rejected mutations, the genuine control, and the final full count. A nonzero exit from the driver, an empty log or a missing marker is a failure. The reported failing subprocesses for deliberately bad inputs are expected. Source hashes are authoritative for source comparison. Paths, compiled object bytes, timings, thread IDs and exports may vary across machines.

The output includes Git checkouts of pinned dependencies, Lake caches, object files, a large dependency graph and a full export. Plan for several GiB per environment in addition to the toolchains, with the full Mathlib cache in 4.36. Run one edition at a time. The drivers use one Lean thread and one Cargo build job. If a timeout intervenes, inspect the last log before retrying. Do not mix output directories from different versions.

### Alternatives and limits

- For just the native build and Lean audit, replace `--tools ../r170-tools` by `--no-external` in the 436 command. This omits Nanoda. For the full independent check use the commands above.
- Each edition also accepts separate `--phase prepare`, `--phase build`, `--phase compare` (436 only), and `--phase audit` commands, in that order on the same destination. Supply the listings during preparation and the checker tools for the audit. Do not repeat a completed phase into a populated directory.
- The recorded runs used verified local listings, Git mirrors for the checker tools and pinned dependency caches in fresh project directories. Those options are `--mirrors PATH` on tools and `--packages PATH` during preparation. The latter expects the directory of package checkouts with their build artifacts, not the proof project. No previous solution objects were used. The network-only bootstrap depends on continued upstream availability. The included logs do not establish that every platform or fresh network bootstrap works.
- Version 4.24 uses the original Lake manifest. The build includes the real `ExactConstant`, `SparseRulers` and `Ruler170` targets. Version 4.36 uses `upstream/cross-manifest.json`. Its source generator is `checks/port.py` with exact edits in `checks/port-fixes.json`. The comparison imports the untouched reference in a separate directory. Do not use that directory on the solution search path.
- Kernel replay checks the transitive logical declarations at trust level zero. The 4.24 driver adapts the Lean replay algorithm for private names and the quotient package. The 4.36 driver uses that release's kernel replay. The 4.24 export uses the backport documented in `checks/prepare_tools.py`. For 4.36 the bundled `leanexport` is used. Nanoda is built unmodified from its pinned source with a locked dependency graph. Equality of inventories checks coverage. Independent verification applies to the exported terms and still relies on the exporter for their fidelity.
- The files `results/*-assembly.sha256` refer to the audit machine's build outputs. `SHA256SUMS` at the package root covers the distributed files. The archive digest is separate to avoid self-reference.
