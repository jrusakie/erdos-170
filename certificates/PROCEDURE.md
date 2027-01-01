# Certificates for "Erdős Problem 170"

This directory contains the programs and data behind the numerical statements of the paper, and `../verify.py` runs and checks them. Every certificate box of the paper has an entry in `CERTIFICATES.md`; `INDEX.md` translates directory names to sections of the paper.

The complete numerical run checks the finite inequalities of the analytic proof. Sections 3 to 10 of the paper show how they imply the lower bound. The formal proof in Lean, the separate short calculations and the higher-precision enclosures have their own checks. Start with the [reproduction guide](../REPRODUCIBILITY.md).

## Requirements and installation

Use CPython 3.12 and the packages pinned in `requirements.txt`. Set up a virtual environment outside this tree. Use an isolated, empty work directory for each validation and keep its records.

```sh
python3.12 -m venv ../env-numbers
../env-numbers/bin/python -m pip install --require-hashes --only-binary=:all: -r certificates/requirements.txt
. ../env-numbers/bin/activate
```

## Commands

```
python3 verify.py list [-v]                    groups and steps, expected time and memory
python3 verify.py integrity                    SHA-256 of every distributed file: nothing changed, missing or added
python3 verify.py validate --quick             recomputes the short steps, checks all claims
python3 verify.py validate --full --clean      recomputes every step of the proof and every cross-check, checks all claims
python3 verify.py validate --only cluster -v   one or several groups, every comparison printed
python3 verify.py regenerate                   recomputes the outputs and compares them with the stored ones
python3 verify.py controls                     negative controls: altered inputs must be rejected
```

The exit status is 0 only if everything requested passed. Nothing is written inside the package: the work is done in a disposable copy (`--work DIR`, default a new temporary directory), which also receives a JSON report with the versions of Python, NumPy (with its BLAS), SciPy, FLINT, numba and the platform, and time and peak memory of each step. A long run can be interrupted and continued with `--work DIR --resume`: finished steps are kept, and a step is repeated if its program, its arguments or an input has changed; `regenerate --work DIR --resume` after `validate --full --work DIR` checks the completed steps and runs the two generators separately.

Use `validate --full --clean` for a release check. This requires an empty work directory and the six pinned package versions. The driver removes the outputs of the selected steps before running them. It checks all groups, stops on a failed subprocess, and tests at the end that every step still has its original inputs and its newly generated outputs. A complete report has `clean` and `complete` true, `resume` and `restricted` false, and no entries under `not_recomputed` or `stored_results_of_other_groups`. Never accept a work directory from another party. A resumed run trusts its local state file. Use `regenerate --resume` immediately afterwards in your own work directory for the separate output comparison, including the two candidate generators. A match within a tolerance is a reproducibility check only. No such tolerance is used to relax a bound in `validate`.

Every step runs with one thread (`OMP_NUM_THREADS` and its relatives are set to 1), `PYTHONHASHSEED=0`, and the numba cache inside the work directory. `--jobs N` runs independent steps in parallel.

| group | steps | in `--quick` | time quick | time full | peak MB |
|---|---|---|---|---|---|
| `reference` | 19 | 8 | 39 s | 1089 s | 1180 |
| `auxiliary` | 4 | 4 | 22 s | 22 s | 198 |
| `localization` | 50 | 7 | 136 s | 3488 s | 1192 |
| `data` | 3 | 3 | 0.6 s | 0.6 s | 39 |
| `identity` | 8 | 8 | 41 s | 41 s | 81 |
| `coercivity` | 24 | 11 | 54 s | 160 s | 555 |
| `kernels-legendre` | 5 | 5 | 70 s | 70 s | 154 |
| `kernels-mixture` | 3 | 2 | 8.2 s | 536 s | 274 |
| `kernels-uniform` | 5 | 5 | 5.1 s | 5.1 s | 42 |
| `cluster` | 10 | 9 | 147 s | 266 s | 315 |
| `gap-excess-large` | 13 | 7 | 96 s | 6370 s | 255 |
| `gap-excess-small` | 8 | 4 | 62 s | 1043 s | 177 |
| `assembly` | 2 | 2 | 2.3 s | 2.3 s | 44 |
| `transfer` | 9 | 9 | 53 s | 53 s | 271 |
| total | 163 | 84 | 736 s | 13147 s | 1192 |

These historical times and memory figures are indicative. They refer to individual computations in an earlier environment. Use the records from the actual run to measure this edition. `--quick` replaces the long steps by their stored results and prints a list of the steps that it did not recompute; the final inequalities of every group are always evaluated.

## What `validate` compares

After the steps of a group have run, `driver/check.py` reads their outputs and compares them with `claims.json`, which contains the numbers printed in the paper as decimals and as fractions, with the LaTeX label of the statement. All comparisons are made in exact rational arithmetic; the head of `check.py` states how a printed ball, a dyadic number or a binary64 number becomes a rational bound. In addition the driver checks the links between the parts: the ranges of V cover [0, V_0], the kernels used in the budgets are the certified ones, the declared constants dominate the computed ones.

## Exact reproduction

The two generator outputs must agree byte for byte with their own archived inputs. They are checked separately from the fixed inputs in `checks/candidates/fixed`. The 367 remaining outputs must have identical bytes or differ only in strictly identified elapsed-time fields. See [the timer grammar](driver/timing.py). The reader reconstructs the original byte streams from the numerical data and the recorded times. Numeric tolerances are zero. Any other difference stops the check.

Validation and reproduction answer different questions. A numerically distinct result might still establish an inequality. This edition requires both valid inequalities and reproducible output. The [full procedure](../review/arithmetic.py) also reads the raw operands, repeats selected bounds by independent methods, and tests deliberately altered data.

## Data formats

JSON, JSON lines, text, `.npy` vectors of binary64 numbers, and `.npz` containers read with `allow_pickle=False`. The 64 certificate files of the localization and a few tables are nested containers; `code/lib/dataio.py` documents their encoding. No distributed file is a pickle, and no program reads one.

## What is not included

* The optimiser that found the dual certificates of the localization, and the numerical design of the kernels, of the weights and of the shares. None of this is needed: the verifiers accept multipliers from any source.
* The original pickle files of the localization certificates (267 MB). `tools/convert.py` and `tools/conversion.json` record the conversion.
* Earlier versions of programs and outputs that are not part of the final chain, reviews, and working notes.
* Runs with other parameters than those of the paper, except those listed as `cross-check` in `steps.json`.

## Trust

A reader who accepts the result of `validate --full` relies on: the paper for the reduction to the inequalities; Python, NumPy, FLINT/Arb, python-flint, and (for one of the two coercivity certificates) numba/LLVM; for the binary64 parts, IEEE 754 arithmetic as stated in `CERTIFICATES.md`; and the programs in `code/` and `driver/`. The two localization checks use different arithmetic and share the data reader. The coercivity inequality is proved with two different discretisations; both use the library for piecewise polynomials (`code/refaudit/core.py`), as most groups do, so an error in that library could affect several certificates. The SHA-256 values protect against damaged files, not against wrong mathematics: the negative controls change an input and its hash together.
