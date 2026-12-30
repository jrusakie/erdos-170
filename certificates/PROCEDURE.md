# Certificates for "Erdős Problem 170"

This directory contains the programs and data behind the numerical statements of the paper, and `../verify.py` runs and checks them. Every certificate box of the paper has an entry in `CERTIFICATES.md`; `INDEX.md` translates directory names to sections of the paper.

What the certificates prove: the reference values with error bounds, and all numerical inequalities in the lower bound (localization, coercivity, kernels, cluster, gap and excess budgets, final sum). What they do not prove: the analytic arguments, which are in the paper, and the statement that the infimum of the masses equals the limit of the problem, which is formalised in Lean in `../lean`. The digits beyond the reference enclosure are certified by the separate program `../constant.py`.

## Requirements and installation

* Python 3.12 or later. `verify.py` itself uses the standard library only.
* The programs it starts need NumPy, SciPy, python-flint, numba and mpmath in the versions of `requirements.txt`. The file pins every wheel by hash for macOS (arm64) and Linux (x86_64, aarch64), Python 3.12 and 3.13.

With `uv` (any other virtual environment works too):

```
uv venv --python 3.12 env
uv pip install --python env/bin/python --require-hashes --only-binary :all: -r certificates/requirements.txt
```

or with `pip`: `python3.12 -m venv env && env/bin/pip install --require-hashes --only-binary :all: -r certificates/requirements.txt`.

Then use `env/bin/python verify.py ...`, or any Python 3.12 with `--python env/bin/python`. Put the environment outside the package or in a directory that `integrity` does not cover (it covers `verify.py` and `certificates/`).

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

The exit status is 0 only if everything requested passed. Nothing is written inside the package: the work is done in a disposable copy (`--work DIR`, default a new temporary directory), which also receives a JSON report with the versions of Python, NumPy (with its BLAS), SciPy, FLINT, numba and the platform, and time and peak memory of each step. A long run can be interrupted and continued with `--work DIR --resume`: finished steps are kept, and a step is repeated if its program, its arguments or an input has changed; `regenerate --work DIR --resume` after `validate --full --work DIR` compares without computing again.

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

(Seconds on an Apple silicon Mac under other load; see [the run record](../REPRODUCIBILITY.md).) `--quick` replaces the long steps by their stored results and prints a list of the steps that it did not recompute; the final inequalities of every group are always evaluated.

## What `validate` compares

After the steps of a group have run, `driver/check.py` reads their outputs and compares them with `claims.json`, which contains the numbers printed in the paper as decimals and as fractions, with the LaTeX label of the statement. All comparisons are made in exact rational arithmetic; the head of `check.py` states how a printed ball, a dyadic number or a binary64 number becomes a rational bound. In addition the driver checks the links between the parts: the ranges of V cover [0, V_0], the kernels used in the budgets are the certified ones, the declared constants dominate the computed ones.

## Verdicts of `regenerate`

* `identical`: same bytes;
* `equal up to timing`: equal after removing elapsed times;
* `equal within tolerance`: numbers agree within the tolerance declared for the file in `driver/compare.py`, with the reason (binary64 linear algebra depends in the last bits on the BLAS library and the compiler; printed radii may depend on the version of FLINT);
* `different`: anything else; the command fails.

The generators (`ref.hpsolve`, `ref2.ysolve`) produce candidates in floating point. The certificates do not trust them: they accept any candidate that satisfies the inequalities.

## Data formats

JSON, JSON lines, text, `.npy` vectors of binary64 numbers, and `.npz` containers read with `allow_pickle=False`. The 64 certificate files of the localization and a few tables are nested containers; `code/lib/dataio.py` documents their encoding. No distributed file is a pickle, and no program reads one.

## What is not included

* The optimiser that found the dual certificates of the localization, and the numerical design of the kernels, of the weights and of the shares. None of this is needed: the verifiers accept multipliers from any source.
* The original pickle files of the localization certificates (267 MB). `tools/convert.py` and `tools/conversion.json` record the conversion.
* Earlier versions of programs and outputs that are not part of the final chain, reviews, and working notes.
* Runs with other parameters than those of the paper, except those listed as `cross-check` in `steps.json`.

## Trust

A reader who accepts the result of `validate --full` relies on: the paper for the reduction to the inequalities; Python, NumPy, FLINT/Arb, python-flint, and (for one of the two coercivity certificates) numba/LLVM; for the binary64 parts, IEEE 754 arithmetic as stated in `CERTIFICATES.md`; and the programs in `code/` and `driver/`. The localization is verified by two programs that share no code and use different arithmetic. The coercivity inequality is proved with two different discretisations; both use the library for piecewise polynomials (`code/refaudit/core.py`), as most groups do, so an error in that library could affect several certificates. The SHA-256 values protect against damaged files, not against wrong mathematics: the negative controls change an input and its hash together.
