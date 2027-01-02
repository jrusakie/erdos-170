# Verification of the restricted sparse-ruler result

The [definitions](../lean/Ruler170/FocusQuestion.lean), the [window](../lean/Ruler170/Window.lean) and the [main theorem](../lean/Ruler170/FocusDetermination.lean) specify the answer to problem 170. The [table of results](../CLAIMS.md) links each statement to its evidence. Each record below concerns the exact source inventory and the computations listed for its stage. A reader can [repeat them locally](../REPRODUCIBILITY.md) without a GitHub account.

The source check also constructs the six negative tests of the finite weight criterion from [the positive specification](drivers/checks/lean/WeightSpec.lean). It compares the [altered file](drivers/checks/lean/WeightAltered.lean) byte for byte and checks the six expected error locations. The Lean stage then requires rejection at those locations.

## Five records

| Stage | What is required | Earlier records |
|---|---|---|
| `lean` | A new Nanoda build, checked dependency archives, 2,749 new project compilations, 13,745 file comparisons, statement and input checks, rejection tests and 2,749 ordinary kernel replays | None |
| `independent` | Source recovery, document checks and direct reading of the seven signs, an interpreted evaluation, standalone decimal calculations, declaration and axiom checks, the 16 theorems of [Article.lean](Article.lean), three exports, structural comparisons, rejection tests and Nanoda | `lean` |
| `arithmetic` | 163 validation steps, 527 comparisons, 2 generators, comparison of 367 further files, deliberate corruptions, a separate 18-stage calculation, and checks of directed bounds, matrices and polynomial data | None |
| `fresh` | A single `leanchecker -v --fresh Ruler170.WeightLimit` replay starting in a fresh environment, with input and file checks before and after | All three above |
| `close` | Rereading the ledgers, compound checks, numerical and supplementary records, all links between stages and the final inventory | All four above |

The two branches of the calculation can proceed concurrently. The five packs are named `erdos170-STAGE.tar.gz`. The last record is tied to the preceding four by the SHA-256 digests of the packs and their reports. Each pack has its own inventory. The top-level source manifest is separate, so it need not contain its own digest or that of a later report.

### Formal scope

The [ordinary and fresh checks](drivers/stages.py) execute the release checker. The ordinary checks treat a module's imports as its environment. In the fresh check the root includes the whole project. Project modules are compiled under a closed import path. External library objects come from the specified dependency archives. The [resolution tests](drivers/resolution.py) and [input checks](drivers/quality.py) include a comparison against the archived problem, probes of changed statements, dependencies and proofs, and evaluation of the rational block data. The [seed check](seeds/check.py) reads the rational witness and checks the computations that produced the seed tables.

The [finite reading](digit_check.py) checks all eight numerators and the seven corresponding signs against `Ruler170.Balanced.seven`. A second statement changes the first sign. Lean must reject that statement with the two specified types. The [smaller calculation](../READER.md) uses the same test and also allows comparison with the files in the submission reviewed in frwc5c.

The [interpreter check](evaluator.py) runs [`calculate`](../lean/Ruler170/RapidEmit.lean#L87) on each precision from 0 through 247 bits. For this range the definition returns the same [rational number](../lean/Ruler170/RapidAmount.lean#L13). The reader checks the numerator and denominator at both ends, compares all 248 outputs with the rational and tests a perturbation of one unit in its last decimal place. These are execution tests of the first branch. The kernel proof of the error bound covers both branches. The calculation of 100 decimal places uses the separate interval program.

The [declaration list](declarations.tsv) includes the module, line number, kind, role, coverage and transitive axiom set for 911 selected names. The letters `C`, `Q` and `P` denote `Classical.choice`, `Quot.sound` and `propext`. A `0` indicates no axioms. The main and supplementary exports have 170 and 195 roots. They cover 118,289 and 67,271 declarations respectively, including 65,380 common declarations. Their union has 120,180 distinct declarations. See [the supplementary inventory](supplement/README.md) for the selection rule and the difference between checking the raw logs and checking the compact report.

The [article check](article.py) concerns [Article.lean](Article.lean), which proves 16 results of the article from the project, in the notation of the article and with the hypotheses printed there. Lean compiles the file, and the axioms of its theorems are compared with the three permitted ones. LeanChecker replays the compiled module. One statement is then altered at a time, and Lean must reject each of the 16 copies inside the altered theorem and accept the other 15 theorems. The theorems are exported with all their dependencies and read by Nanoda, which also prints their statements. A prefix of that export with a changed type or a changed proof must be rejected.

The [export checks](drivers/external.py) compare the declaration data of the main and supplementary exports, including proof terms, with the imported environment. The independent kernel is [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). The selected graphs must contain exactly the three permitted axioms. A conditional declaration is checked with the hypotheses in its type. In particular, compare [the integral characterization](../lean/Ruler170/FocusDetermination.lean#L42) with results conditional on supplied data or successful decoding.

### Numerical scope

[The isolated solver](numerals.py) places `constant.py` alone in a new directory. It computes the stationary mass at 40 and 100 places. Rational comparisons check its transcripts against the manuscript, the stated error, the earlier bounds and the responses to altered inputs. The record includes the original transcripts. Theorem 1.1 identifies this mass with the limit.

In `arithmetic.json`, `identical` and `timing_only` count the 367 derived files. The distinct `generators_identical` field counts the two inputs that must be regenerated byte for byte.

[The full arithmetic driver](arithmetic.py) uses the declared bounds unchanged. It retains detailed records of the interval computations and files with differing time fields. The [archive reader](../checks/audit_certificates.py) and separate rational tests use the archive in the matching source tree. Read the [reproduction guide](../REPRODUCIBILITY.md#full-numerical-archive) for what is recomputed. The controls are deliberate tests of rejection. A crash or an unrelated diagnostic does not count as a rejection.

## Reading an authenticated run

The [workflow](../.github/workflows/verify.yml) binds the source inventory to the Git commit. Every job runs on a standard GitHub-hosted runner with Ubuntu 24.04. For each stage [one script](hosted.sh) installs the pinned Lean release and Python packages and runs [the same driver](run.py) available to the reader. The working directory passes from one job to the next as an artifact of the run. Its SHA-256 digest is an output of the job that wrote it, and the next job compares that digest before unpacking.

After a computation, a separate job checks the pack against the source commit, the run identifier and its prerequisite packs. It then issues an artifact attestation for the pack it read, which records the repository, workflow, source revision and file digest of that audit. [REPRODUCIBILITY.md](../REPRODUCIBILITY.md) gives the commands to run the computations themselves on another machine.

Use the [Actions list](https://github.com/jrusakie/erdos-170/actions/workflows/verify.yml?query=branch%3Averification%2Fedition-4.2) and select the successful run for the **exact** commit being examined. Start from a clean clone of the release tag, `git clone --branch certificate-v4.2.0 https://github.com/jrusakie/erdos-170.git`, because `main` may include later corrections to the documents. With authenticated GitHub CLI access, set `RUN` to the numeric run identifier. With a matching set of five published packs, the download step can be omitted. Repository artifacts on Actions have a limited lifetime.

```sh
set -eu
repo=jrusakie/erdos-170
commit=$(git rev-parse HEAD)
: "${RUN:?Set RUN to the numeric identifier of the completed verification}"
test "$(gh run view "$RUN" --repo "$repo" --json headSha --jq .headSha)" = "$commit"
test "$(gh run view "$RUN" --repo "$repo" --json conclusion --jq .conclusion)" = success
mkdir ../records-170
for stage in lean independent arithmetic fresh close
do
  gh run download "$RUN" --repo "$repo" --name "record-$stage" --dir ../records-170
  gh attestation verify "../records-170/erdos170-$stage.tar.gz" \
    --repo "$repo" --deny-self-hosted-runners \
    --signer-workflow "$repo/.github/workflows/verify.yml" \
    --source-ref refs/heads/verification/edition-4.2 --source-digest "$commit"
done
python3.12 -IB review/audit.py --folder ../records-170 --stage close \
  --commit "$commit" --run "$RUN"
```

The flag `--deny-self-hosted-runners` concerns the **signing job**. The workflow requests a GitHub-hosted runner for every other job as well. Check the attestation's invocation identifier as well as the commit and the digest when tracing a particular run. [The archive reader](audit.py) extracts only ordinary files in a new temporary directory. It uses verification programs from the chosen source tree, never programs from the downloaded records.

## Data retained

* `report.json` identifies the source, stage, timestamps, inputs and files. `SHA256SUMS` inventories the pack contents. `observations.json` and the per-process records distinguish wall time, CPU time, memory and exit status where recorded. Each stage also has a short `REPORT.md`.
* In portable text, `@SOURCE`, `@WORK`, `@TOOLCHAIN`, `@DEPENDENCIES`, `@NANODA` and `@PYTHON` stand for the corresponding local paths. `@TEMPDIR` and `@HOME` stand for the temporary and home directories. [The record writer](records.py) retains raw digests and separate digests for the shortened text.
* Large regenerable objects such as the raw primary export are represented by their size, digest and structural checks. To inspect these objects directly, retain the work area of a local reproduction. Wall times and resource readings naturally vary. Numerical equivalence uses the precise comparison rule in the numerical driver.
