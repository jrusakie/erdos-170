# An exact characterization of the restricted sparse-ruler constant (Erdős problem 170)

**We determine the limit in Erdős problem 170 exactly, through three integral equations. The proof is complete in Lean 4.**

Juan Rusakiewicz Serna · Independent Researcher, Spain · [ORCID](https://orcid.org/0009-0005-3830-8689) · [Contact](mailto:juan@rusakiewicz.com) · Preprint of 2 January 2027

[Article](paper/constant.pdf) · [Main theorem](paper/constant.pdf#page=3) · [Four-page note](paper/brief.pdf) · [Guide to the proof](REFEREE.md) · [Results and evidence](CLAIMS.md) · [Reproduction](REPRODUCIBILITY.md) · [Verification records](review/README.md)

[![Verify Erdős 170](https://github.com/jrusakie/erdos-170/actions/workflows/verify.yml/badge.svg?branch=verification%2Fedition-4.2&event=push)](https://github.com/jrusakie/erdos-170/actions/workflows/verify.yml?query=branch%3Averification%2Fedition-4.2)

Let $F(N)$ be the minimum number of marks in a nonempty subset of $\lbrace 0,\ldots,N\rbrace$ whose differences include every integer from $1$ to $N$. For example, $\lbrace 0,1,4,6\rbrace$ has the differences $1,4,6,3,5,2$ and three marks give only three pairs, so $F(6)=4$. [Erdős problem 170](lean/upstream/170.lean.txt) asks for the limit of $F(N)/\sqrt N$. The answer is

$$
c=\lim_{N\to\infty}\frac{F(N)}{\sqrt N}=a+\int_b^1 h(t)\thinspace dt
=1.5610178211032992034381358678503554035819193\ldots
$$

[Page 1 of the note](paper/brief.pdf#page=1) gives the three equations and the polynomial window that determine $a,b,h$ and an auxiliary function $w$. They involve neither rulers nor a minimization over measures. The **squared** ratio tends to $2.43677663780209183593\ldots$. As in the original question, all marks lie in $\lbrace 0,\ldots,N\rbrace$.

## What is proved

A finite positive measure on $[0,1]$ is *feasible* if its difference distribution dominates length on $[\text{−1},1]$. Proposition 2.6 shows that the limit is the least mass of a feasible measure. The equations determine that minimum and every measure that attains it.

| Result | Theorem in Lean |
|---|---|
| The function $F$ is the one in the [archived question](lean/upstream/170.lean.txt). | [`Ruler170.Question.minimum_eq`](lean/Ruler170/FocusQuestion.lean#L64) |
| The equations have exactly one solution in the window, and its mass is the limit of $F(N)/\sqrt N$ over all $N$. | [`Erdos170.erdos170.integral_limit`](lean/Ruler170/FocusDetermination.lean#L42) |
| Every feasible finite measure has at least this mass. The solution and its reflection are the only measures that attain it. | [`Erdos170.erdos170.determination`](lean/Ruler170/FocusDetermination.lean#L63) |
| For every $n$ an explicit rational number lies within $2^{-n}$ of $c$. | [`Erdos170.erdos170.effective_limit`](lean/Ruler170/FocusDetermination.lean#L58) |
| The first 73 decimal places of $c$ and of $c^2$. | [`Erdos170.Article.decimals`](review/Article.lean#L454) |

The formal proof requires no external numerical hypotheses and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Lean's kernel replays all 2,749 project modules. The independent kernel Nanoda checks the exported theorems with their dependencies. [Sixteen theorems](review/Article.lean) state the main numbered results of the article in its own notation. The article also gives an analytic proof with separate certificates, and enclosures of $c$ and $c^2$ to 100 decimal places.

## From the signed series to three integral equations

The earlier editions gave the limit as a signed series. The automated review of [frwc5c](https://erdosproblemaday.com/submission/frwc5c), dated 25 December 2026, accepted its error bound and found that evaluating its first coefficient by enumeration was impractical. The [first submission](https://erdosproblemaday.com/submission/5ufz4q) received the same assessment. The integral equations answer this objection. They determine the limit without the finite search over integer arrays used in the earlier formula.

* **The number.** [The integral theorem](lean/Ruler170/FocusDetermination.lean#L42) proves existence and uniqueness in the window and identifies the limit with the integral above. [The minimum theorem](lean/Ruler170/FocusDetermination.lean#L63) covers arbitrary feasible finite measures and classifies equality up to reflection.
* **Its digits.** [One rational number](lean/Ruler170/RapidAmount.lean#L13) is within $4.14\cdot10^{-75}$ of $c$. This fixes 73 decimal places of both $c$ and $c^2$. [A rational algorithm](lean/Ruler170/FocusDetermination.lean#L58) has error below $2^{-n}$ for every requested $n$. The standalone program [constant.py](constant.py) computes an enclosure directly from the equations. Section 11 and Appendix M give the 100-place enclosures and the bit cost.
* **The earlier series.** [Its first seven signs](lean/Ruler170/FastSigns.lean#L124) are proved in Lean without the large enumeration. The finer enclosure gives the sum of the first 327 terms in 220 blocks of one or two terms, and 275 individual signs through position 321. The 331 signed digits in Appendix M belong to the new expansion.

The [reader guide](READER.md) gives a shorter Lean check. It compares the earlier integer definitions, builds 394 modules and tests the seven digits against the theorem. Changing the first sign must produce a type mismatch.

## The main argument in three pages

1. **Page 1 of the note.** Read the definition. Run `python3 -IB checks/quintic.py` using only the Python standard library. The polynomial and plateau printed there, combined with an atom at zero and rescaled, give $c^2<2.4373$. See Appendix K and the [Lean proof](lean/Ruler170/QuinticBound.lean). This elementary bound is independent of the optimality argument.
2. **Page 2.** Proposition 2.6 turns the limit into a minimum over feasible measures. The measure $a\delta_0+h(t)\thinspace dt$ in Theorem 1.1 is feasible, giving $c\le m_\ast$. Section 10 proves $c\ge m_\ast$ by comparison with every feasible measure.
3. **Page 3.** Sum the three rows for any competitor of mass $M$ with $M^2\le2.43677664$. Larger masses already exceed $m_\ast$. The remaining coefficient of $q$ is at least $0.0252-0.010-0.004416-0.01001=0.000774$. The same projections occur in all three rows, and one of them cancels exactly. This yields $M^2\ge m_\ast^2$. The [guide to the proof](REFEREE.md) gives the source of each row.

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

The standalone calculation of the mass needs only [constant.py](constant.py), NumPy and python-flint, and is independent of the lower-bound proof. The 18-stage calculation uses trial coefficients and multipliers in a new directory. Its 113 declared inputs exclude the old numerical bounds. The [longer reproduction](REPRODUCIBILITY.md) checks 163 validation steps, two generators and the independent checks.

## How to read the verification

Start with the three formulations [by equations](lean/Ruler170/FocusQuestion.lean#L74), [by rational approximation](lean/Ruler170/FocusQuestion.lean#L79) and [by finite integer tests](lean/Ruler170/WeightLimit.lean#L30). The [matrix of results](CLAIMS.md) gives the hypotheses of each result, its Lean theorem or analytic proof, and the calculations it uses.

The [verification procedure](review/README.md) checks the source build, kernel replay, three exports to Nanoda and the numerical calculations. Every stage runs on a standard GitHub-hosted runner, and [a fork can repeat the whole verification](REPRODUCIBILITY.md#on-github). The badge reports the workflow status on the verification branch. Each attestation identifies the source revision, workflow and report.

Edition 4.2.0 proves the same theorems as [edition 4.1.0](https://github.com/jrusakie/erdos-170/releases/tag/certificate-v4.1.0). Its proofs in 24 Lean modules take the kernel less time and memory. The mathematics of the article and the numerical certificates are the same.

## Earlier work and scope

| Work | What carries over |
|---|---|
| Chen and Gu, Prop. 5.2 | The compact measure relaxation gives a lower bound. |
| [Anonymous submission v2dery](https://erdosproblemaday.com/submission/v2dery) | The transfer and variational identity, and a finite integer description. The 50 printed listings are checked and 25 modules ported. |
| Eriksson, Thm. 1.2 and Cor. 1.3 | A second reduction, used in the previous direct proof. |
| [Martini, 9yx3u8](https://erdosproblemaday.com/submission/9yx3u8) | Verified upper bound on the squared ratio. |
| [jartox11, c4ndx9](https://erdosproblemaday.com/submission/c4ndx9) | Verified obstruction to one linear relaxation. It does not bound $c^2$ from above. |
| [Castro Puertas, v2](https://hexagonmath.org/2612.03517v2) | $2.43625<c^2<2.436776637802093$. The value of $m_*^2$ in Theorem 11.1 lies in this interval. |
| Yang and Liao, Thm. 1.3 | The lower bound conflicts with a restricted ruler upper bound. Appendix K separately tests the square-root step in their proof. |

See the [comparison with prior work](PRIOR-WORK.md) for precise statements, the other sources, versioned links, the scope of each check and the anonymous series' effective error.

## Author contributions and use of AI

Juan Rusakiewicz Serna directed the research, set its objectives and verification priorities, and takes responsibility for its publication. [Section 12.6](paper/constant.pdf#page=72) describes the use of AI in developing the proofs, software and manuscript. The [project notice](NOTICE) identifies the contributions to individual results.

[Lean credits](lean/NOTICE.md) · [Rights](LICENSE) · [Citation](CITATION.cff)
