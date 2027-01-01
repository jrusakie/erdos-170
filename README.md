# An exact characterization of the restricted sparse-ruler constant (Erdős problem 170)

**Proposed solution** · Preprint of 1 January 2027 · [Verification records](review/README.md)

Juan Rusakiewicz Serna · Independent Researcher, Spain · [ORCID](https://orcid.org/0009-0005-3830-8689) · [Contact](mailto:juan@rusakiewicz.com)

[Four-page note](paper/brief.pdf) · [Article](paper/constant.pdf) · [Referee's guide](REFEREE.md) · [Claims and evidence](CLAIMS.md) · [Reproduction](REPRODUCIBILITY.md)

[![Verify Erdős 170](https://github.com/jrusakie/erdos-170/actions/workflows/verify.yml/badge.svg?branch=verification%2Fedition-4&event=push)](https://github.com/jrusakie/erdos-170/actions/workflows/verify.yml?query=branch%3Averification%2Fedition-4)

Let $F(N)$ be the minimum number of marks in a nonempty subset of $\{0,\ldots,N\}$ whose differences include every integer from $1$ to $N$. The proposed answer to [Erdős problem 170](lean/upstream/170.lean.txt) is

$$
c=\lim_{N\to\infty}\frac{F(N)}{\sqrt N}=a+\int_b^1 h(t)\,dt
=1.5610178211032992034381358678503554035819193\ldots
$$

[Page 1 of the note](paper/brief.pdf#page=1) gives three equations and a polynomial window that determine $a,b,h$ and an auxiliary function $w$. They involve neither rulers nor a minimization over measures. The **squared** ratio tends to $2.43677663780209183593\ldots$. Restricting the marks to the given interval is essential.

## What changed since frwc5c

The [earlier review](https://erdosproblemaday.com/submission/frwc5c) found that the signed series had a proved error bound but evaluating its first coefficient by enumeration was impractical. The [first submission](https://erdosproblemaday.com/submission/5ufz4q) received the same assessment.

The [reader guide](READER.md) gives a shorter Lean check. It compares the earlier integer definitions, builds 394 modules and tests the seven digits against the theorem. Changing the first sign must produce a type mismatch.

* **An independent definition of the number.** [The integral theorem](lean/Ruler170/FocusDetermination.lean#L42) asserts existence and uniqueness in the window and identifies the limit with the integral above. [The question in Lean](lean/Ruler170/FocusQuestion.lean#L64) compares the counting functions by reduction. [The minimum theorem](lean/Ruler170/FocusDetermination.lean#L63) covers arbitrary feasible finite measures and classifies equality up to reflection.
* **A calculation with a proved error.** [The rational value](lean/Ruler170/RapidAmount.lean#L12) is within $4.14\cdot10^{-75}$ of $c$. The interval fixes 73 decimal places of both $c$ and $c^2$. [A rational algorithm](lean/Ruler170/FocusDetermination.lean#L58) has error below $2^{-n}$ for every requested $n$. The [interpreter test](review/evaluator.py) exercises the first branch, which returns that rational for each request up to 247 bits. The standalone program [constant.py](constant.py) computes an enclosure directly from the equations. The 100-place enclosures and the bit complexity argument have separate evidence.
* **The earlier series itself.** [Seven signed digits](lean/Ruler170/FastSigns.lean) are proved without the large enumeration. The finer enclosure gives the sum of the first 327 terms in 220 blocks of one or two terms. Each two-term block determines a weighted sum. A separate rule gives 275 individual signs through position 321. The 331 signed digits in Appendix M concern the new expansion.

## Five minutes to the crucial inequality

1. **Page 1.** Read the definition. Run `python3 -IB checks/quintic.py` using only the Python standard library. The polynomial and plateau printed there, combined with an atom at zero and rescaled, give $c^2<2.4373$. See Appendix K and the unconditional [Lean proof](lean/Ruler170/QuinticBound.lean). This elementary witness is independent of the optimality argument.
2. **Page 2.** Check the two directions of Proposition 2.6. A positive measure on $[0,1]$ is feasible if its difference distribution dominates length on $[-1,1]$. The least feasible mass is $c$. The proposed measure $a\delta_0+h(t)\,dt$ is feasible, so $c\le m_*$. The reverse inequality is the main issue.
3. **Page 3.** Sum the three rows for any competitor of mass $M$ with $M^2\le2.43677664$. The remaining coefficient of $q$ is at least $0.0252-0.010-0.004416-0.01001=0.000774$. The same projections occur in all three rows. One cancels exactly. This yields $M^2\ge m_*^2$. The [referee's guide](REFEREE.md) identifies precisely what must be verified to use these rows.

For a second elementary check the positive pair differences of $\{0,1,4,6\}$ are $1,4,6,3,5,2$. Three marks give at most three pairs, hence $F(6)=4$.

## Reproduce the calculation

Use a fresh checkout. The following commands assume CPython 3.12 and a compiler supporting C11 and 128-bit integers. Use new directories outside the checkout.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB checks/quintic.py
python3 -IB checks/regroup.py --check checks/candidates/ReadPairs.expected
python3.12 -m venv ../numeric-env
py=../numeric-env/bin/python
"$py" -m pip install --require-hashes --only-binary=:all: -r certificates/requirements.txt
"$py" -IB constant.py --digits 40
"$py" -IB checks/precision.py --controls
"$py" -IB checks/fast.py --report ../short-record
"$py" -IB checks/fast.py --check-report ../short-record
"$py" -IB checks/fast_controls.py ../short-record
```

The standalone calculation of the mass needs only [constant.py](constant.py), NumPy and python-flint. It has no access to the lower-bound proof. The 18-stage calculation uses trial coefficients and multipliers in a new directory. Its 113 declared inputs exclude the old numerical bounds. The [longer reproduction](REPRODUCIBILITY.md) checks 163 validation steps, two generators and the independent checks.

## How to read the verification

Start with the three formulations [by equations](lean/Ruler170/FocusQuestion.lean#L74), [by rational approximation](lean/Ruler170/FocusQuestion.lean#L79) and [by finite integer tests](lean/Ruler170/WeightLimit.lean#L30). The proof of the integral characterization has no external numerical hypothesis. The [claim matrix](CLAIMS.md) identifies which auxiliary results are implications, which have separate numerical inputs, and where the analytic arguments are used.

The [verification procedure](review/README.md) checks the source build, kernel replay, two exports to Nanoda and the numerical calculations. The badge reports the workflow status on the verification branch. Check that the commit is the one you intend to examine. A GitHub attestation identifies the record, its source and the workflow that produced it. The statement and its interpretation remain matters for mathematical assessment.

## Earlier work and scope

| Work | What carries over |
|---|---|
| Chen and Gu, Prop. 5.2 | The compact measure relaxation gives a lower bound. |
| [Anonymous submission v2dery](https://erdosproblemaday.com/submission/v2dery) | The transfer and variational identity, and a finite integer description. The 50 printed listings are checked and 25 modules ported. |
| Eriksson, Thm. 1.2 and Cor. 1.3 | A second reduction, used in the previous direct proof. |
| [Martini, 9yx3u8](https://erdosproblemaday.com/submission/9yx3u8) | Verified upper bound on the squared ratio. |
| [jartox11, c4ndx9](https://erdosproblemaday.com/submission/c4ndx9) | Verified obstruction to one linear relaxation. It does not bound $c^2$ from above. |
| [Castro Puertas, v2](https://hexagonmath.org/2612.03517v2) | $2.43625<c^2<2.436776637802093$. The proposed equality lies inside that interval. |
| Yang and Liao, Thm. 1.3 | The lower bound conflicts with a restricted ruler upper bound. Appendix K separately tests the square-root step in their proof. |

See the [comparison with prior work](PRIOR-WORK.md) for precise statements, the other sources, versioned links, the scope of each check and the anonymous series' effective error.

## Author contributions and use of AI

Juan Rusakiewicz Serna directed the research and set the verification priorities. [Section 12.6](paper/constant.pdf#page=71) describes the use of AI in developing the proofs, software and manuscript. The [project notice](NOTICE) identifies the contributions to individual results.

[Lean credits](lean/NOTICE.md) · [Rights](LICENSE) · [Citation](CITATION.cff)
