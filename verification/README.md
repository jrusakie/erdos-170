# Linux verification of the proposed solution to Erdős problem 170

The [equation preprint](https://github.com/jrusakie/erdos-170/tree/b2b41f2e5a9de7dc0a283f394e9df7194c43fa28) remains a separate, fixed revision.
This branch adds a verification snapshot. The presence of these files makes no claim that a run has succeeded.
See the [workflow history](https://github.com/jrusakie/erdos-170/actions/workflows/verification-436.yml) for the outcome of each job at its exact commit.

## Mathematical scope

The entry module [Ruler170.WeightLimit](project/Ruler170/WeightLimit.lean) imports the question and the weight rule.
The [root inventory](drivers/run/checks/roots.tsv) distinguishes 113 theorem entries and 57 definitions. Read the actual types and [reported dependencies](baseline/gates/lin-axioms.log) alongside [the original statement](../lean/upstream/170.lean.txt).
A replay checks the encoded declarations. Interpretation of the statement, novelty and attribution remain separate questions.
The [notice](../lean/NOTICE.md), [licences](../lean/licenses/), [contribution statement](../NOTICE) and [prior work](../PRIOR-WORK.md) apply to their respective sources. The dependency revisions are in [the lock file](baseline/dependencies.lock.json).

## Evidence and independent checks

1. **Recorded before Actions.** The Linux project began with zero compiled project files. There were 9,117 pinned dependency archives. The 2,744 build receipts and 2,744 ordinary LeanChecker receipts, with both process streams, are in the compressed JSON dictionary. Each entry is indexed by the tag in the corresponding ledger and the file extension. The first 539 compilation receipts refer to the first supervisor. Both the 539 and 960 prefixes are pinned. The original plan hash is retained. The public plan omits only the local origin field for every module. The host checks both representations.
2. **GitHub-hosted audit.** From this checkout run the following command with Python 3.11 or later. It checks the source closure, the recorded object digests, the dependency inventories, the command and exit records, the axiom table and negative tests. The audit reads recorded evidence and cannot independently establish the origin of the earlier logs.

   ~~~sh
   python3 -IB verification/audit.py
   ~~~

3. **Actions on Clouding.** One dedicated ephemeral runner requests the fixed operation for this commit and run. The separate offline service checks the 13,720 actual objects, revalidates the completed ledgers and starts a new official replay. No unfinished earlier replay contributes a pass. The fresh check starts from an empty checker environment using the verified Linux objects. The independent chain then checks the exported declarations, including Nanoda and deliberate corruptions. The final gate rereads both sets of receipts. The observation windows follow one process. A missing record, a timeout or a failed check prevents success.
4. **GitHub-hosted final check.** A separate machine verifies the submitted receipts against the source commit, the checker commands, the independent comparison, the negative controls and the closing inventory. If successful, the hosted workflow signs provenance for the resulting bundle and its checksum list. That provenance covers production of the report. The verification machine remains under the author's control.
5. **Preprint jobs.** Separate hosted jobs target the original preprint commit, with its own smaller Lean project and full numerical archive. They do not purport to rebuild this larger development.

Download the relevant job artifacts from the same attempt. Check each checksum list in its own directory. The following commands verify the provenance of the corresponding files where available.

~~~sh
sha256sum --strict -c SHA256SUMS
gh attestation verify hosted-audit.txt --repo jrusakie/erdos-170 --deny-self-hosted-runners
gh attestation verify bundle.json --repo jrusakie/erdos-170 --deny-self-hosted-runners
~~~

The [Linux drivers](drivers/run) record the original layout and depend on the provisioned toolchain and dependency tree. Their absolute paths are specific to the verification host. For reconstruction use the locked Lean 4.36.0 binaries, the five files per dependency listed in the compressed vendor manifest, the source order in the public plan, and the precise per-module compiler arguments in the receipts. No compiled Lean project objects are distributed here. The separate Nanoda build is identified in [its build record](nanoda-build.json). The numerical archive and the original preprint reproduction instructions remain [here](../REPRODUCIBILITY.md).
