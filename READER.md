# The first seven digits and the numerical value

Juan Rusakiewicz Serna · Preprint of 2 January 2027 · [Citation](CITATION.cff) · [Contributions and rights](NOTICE)

The article determines the limit in Erdős problem 170 exactly, through three integral equations. The [complete project](https://github.com/jrusakie/erdos-170) contains its proof in Lean 4. This guide covers two short companion checks, the first seven digits of the earlier series and the numerical value.

The [four-page note](paper/brief.pdf) starts with the equations. The [article](paper/constant.pdf) gives the analytic proof. Appendix S explains how one can determine individual signs and blocks in the **earlier** series. This is separate from the new series used for efficient evaluation.

The reader archive includes the article, its sources, the short numerical checks below, and 394 Lean modules sufficient for the indicated finite results. A separate Lean inspection utility is included for attribution. The [complete project](https://github.com/jrusakie/erdos-170) is needed to reconstruct the formal proof for all spans, run the 18-stage calculation or regenerate the longer certificates. Use the full archive from the same release. The [notices](NOTICE) and [licences](LICENSE) apply to the materials present in each archive.

## Start with the earlier question

The automated review of the [earlier series](https://erdosproblemaday.com/submission/frwc5c), dated 25 December 2026, singled out the cost of computing even the first coefficient by enumeration. The [seven-digit theorem](lean/Ruler170/FastSigns.lean#L124) proves the following values for those same integers without the large finite searches. The proof uses the one-sided estimate for the third numerator, together with the elementary bounds. It is independent of the high-precision decimal calculation.

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Numerator | 2 | 3 | 6 | 12 | 25 | 50 | 100 | 200 |
| Next numerator minus twice this one | −1 | 0 | 0 | 1 | 0 | 0 | 0 | |

The two [definition blocks](review/spec/previous-digits.json) come from [Algorithm.lean, lines 16–39](https://github.com/jrusakie/erdos-170/blob/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Short170/Short170/Algorithm.lean#L16-L39) and [Arithmetic.lean, lines 14–30](https://github.com/jrusakie/erdos-170/blob/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Short170/Short170/Arithmetic.lean#L14-L30). They are unchanged in the current [algorithm](lean/Ruler170/Algorithm.lean) and [arithmetic](lean/Ruler170/Arithmetic.lean). The proof of positivity used in the latter file has changed. For direct byte comparison, add `--previous /path/to/old-checkout` to the `--inputs` command, giving the root of commit `c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac`.

## Quick calculations

From the extracted directory, using CPython 3.12 and new directories outside the archive, run

```sh
set -eu
shasum -a 256 -c SHA256SUMS
python3.12 -IB review/seven.py --inputs
python3.12 -IB checks/quintic.py
python3.12 -IB checks/regroup.py --check checks/candidates/ReadPairs.expected
python3.12 -m venv ../numeric-env
py=../numeric-env/bin/python
"$py" -m pip install --require-hashes --only-binary=:all: -r certificates/requirements.txt
"$py" -IB constant.py --digits 100
"$py" -IB checks/precision.py --controls
"$py" -IB review/numerals.py > ../numeric-readings.json
```

`--inputs` checks the selected sources without compiling. The two elementary calculations finish with `QUINTIC PASS` and `REGROUP PASS`. The standalone solver prints `PROVED:` followed by interval endpoints. The rational check uses different input data and prints `PRECISION OK controls=5`. The final command compares actual enclosures with the printed claims, runs rejection tests and writes a JSON record. The article proves that the number computed here is the limit in the problem.

## Comparing two numerical searches

Appendix M gives the input for the independent 100-place test in [hundred.json](checks/candidates/hundred.json). The rational verification of that file is independent of the search that produced it. To try the search again, choose a new output path and run

```sh
"$py" -IB checks/make_precision.py ../new-trial.json
"$py" -IB checks/compare_precision.py ../new-trial.json
```

Different linear algebra libraries can produce different trial coefficients. The [comparison](checks/compare_precision.py) checks each file separately with the original residual bounds and all five negative controls. On a common partition it then verifies the polynomial expansion of the residual, the transposition identity and the change in the corrected mass by exact integration. Two calculations of the Chebyshev coefficient norms must agree. Finally, it enlarges each corrected mass by the error bound from Appendix M and checks that the resulting intervals give the same 100 decimal places of both $c$ and $c^2$.

This optional comparison requires the same knots. If the partitions differ, `checks/precision.py --data ../new-trial.json --controls` still tests the proposed file on its own. A rejected trial cannot be used. The fixed file is never overwritten. This separate search is outside the two generators and the 367 derived outputs of the long calculation.

## Optional Lean check

Use Lean 4.36.0 on Apple silicon with macOS or on Linux x86-64. The smaller build still needs the pinned Mathlib dependencies, space for several gigabytes of compiled libraries and a working `curl` for an initial download. Choose a worker count suitable for the available memory. In a shell with Elan and the [pinned toolchain](lean/lean-toolchain) installed, run

```sh
T=$(cd lean && lean --print-prefix)
python3.12 -IB review/seven.py --work ../seven-work --toolchain "$T" --jobs 4
```

To work offline, supply `--cache /path/to/archives` with the 9,117 pinned external dependency archives. The program builds the selected 394 project modules from source, checks 1,970 binary outputs and runs ordinary LeanChecker on `Ruler170.FastSigns`. It asks Lean to check the displayed integers and the entire word against the theorem, then requires a type mismatch for a changed first sign. Expect `FIRST SEVEN PASS`. This check covers the seven digits. The complete edition contains the full proof and its fresh replay at `Ruler170.WeightLimit`.
