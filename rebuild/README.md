# Clean reconstruction of the expanded Lean 4.36 proof

[Workflow](../.github/workflows/clean-436.yml) · [Run history](https://github.com/jrusakie/erdos-170/actions/workflows/clean-436.yml) · [Reference tree](https://github.com/jrusakie/erdos-170/tree/55f2e9881f6606117ff66ff078cc4c994879f6d9/verification)

This experiment checks whether a fresh GitHub-hosted compilation of all 2,744 modules in the dependency closure of `Ruler170.WeightLimit` reproduces the Linux objects used for the LeanChecker and Nanoda checks. The workflow pins the entire Git tree under `verification/` to `65a6bb78a8a9184208f13edc456331487bb47161`. The two workflows report separately. The [Linux verification run](https://github.com/jrusakie/erdos-170/actions/runs/52799185944) covers the checker results. Consult the conclusion of each run at its exact revision before citing a result.

## Method

The workflow uses standard Ubuntu 24.04 x86-64 GitHub-hosted machines. Each job begins with a clean checkout. Each compiler invocation uses one thread, the pinned Lean release, a relative source path and the original compiler options. We restore no project build cache or output from any earlier run. The two jobs using Mathlib unpack the same 9,117 pinned archives obtained from the official Mathlib cache during this run. They check all 45,585 external files against the dependency inventory. The other compilation jobs only need the Lean distribution and their own project prerequisites.

| Stage | Modules compiled from source | Required project inputs from this attempt |
| --- | ---: | --- |
| Common imports | 9 | None |
| Main development | 2,118 | Common imports |
| Ten disjoint groups of case proofs | 594 | Common imports |
| Remaining dependencies and final theorem | 23 | All preceding outputs |

The compiler runs once per module. The partition is derived from the checked dependency graph. Historical timings affect scheduling only. Every transfer is confined to the same workflow run and attempt. Every prerequisite must have the expected file names, digests and recorded source identity. During a full retry, rerun **all** jobs together to maintain that boundary.

For each module we compare the five outputs (`.olean`, `.olean.private`, `.olean.server`, `.ir`, `.ir.sig`) against SHA-256 digests in [the reference ledger](../verification/baseline/compiled.ndjson). The final build job independently rereads all 13,720 reconstructed files. The expected digest of the complete manifest in path-component order is `ec5bf0c21a522518a787f91686bbb9837784e87df4d3b875143b857896ac3aaa`. This same digest appears in [the original Linux inventory](../verification/baseline/lin-verified.json).

A separate GitHub-hosted job rechecks the report against the source, compiler arguments, dependency graph, reference receipts, and inventory. Only this job can attest the provenance of the report, its checksum list and the compiled-file manifest. A discrepancy halts verification. Byte-level identity is an additional reproducibility test. A mismatch requires investigation before drawing a mathematical conclusion.

## Inspection

Run the following checks from the repository root with Python 3.11 or later. They require no Lean installation and do not compile the proof.

```sh
python3 -IB rebuild/clean.py plan
python3 -IB rebuild/test_clean.py
```

The tests use ephemeral parser fixtures. No fixture enters the build or the signed evidence. The workflow keeps intermediate transfers for three days and the completed report for 90 days. The report includes the commands, diagnostics, timings, peak resident memory, exit codes, exact revision and individual file digests. The download name is `clean-build-<run ID>-<attempt number>`. Check the provenance job separately from the upload.

From a new directory containing only the extracted report, set `REV` to the **workflow commit** displayed by GitHub for that run. Use the GitHub CLI to check the three subjects before checking the per-file manifest.

```sh
set -eu
for subject in report.json SHA256SUMS objects.sha256; do
  gh attestation verify "$subject" --repo jrusakie/erdos-170 \
    --signer-workflow jrusakie/erdos-170/.github/workflows/clean-436.yml \
    --source-digest "$REV" --deny-self-hosted-runners
done
sha256sum --strict -c SHA256SUMS
```

The two inner manifests describe the sources in `verification/project/` and the outputs in its `.lake/build/lib/lean/` directory. They can also be checked against a separate reconstruction. Attestations identify the production of these files. Mathematical interpretation and independent review remain separate.
