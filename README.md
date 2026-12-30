# What changed since frwc5c

The [previous review](https://erdosproblemaday.com/submission/frwc5c) accepted the signed series and objected that even its first coefficient required an impractical search.
This edition specifies a number by three integral equations in a fixed window and gives a new proof of global optimality.
A standalone program encloses the proposed mass to 40 decimal places in seconds. We can now compute **the earlier series itself**, in blocks of one or two terms. The finite check goes through position 327 in 220 blocks.
The identification uses a paper proof and computer-assisted inequalities. Lean proves the reduction and the first seven earlier signs unconditionally. The sharper numerical conclusions have explicit external hypotheses.

## An exact characterization of the restricted sparse-ruler constant (Erdős problem 170)

**Erdős problem 170 · Preprint dated 30 December 2026 · Companion package 3.1.0**

Juan Rusakiewicz Serna · Independent Researcher, Spain · [ORCID](https://orcid.org/0009-0005-3830-8689) · [Contact](mailto:juan@rusakiewicz.com)

[Four-page note](paper/brief.pdf) · [Full proof](paper/constant.pdf) · [Referee's guide](REFEREE.md) · [Claims and evidence](CLAIMS.md) · [Reproduction](REPRODUCIBILITY.md) · [Lean](lean/LEAN.md)

Let $F(N)$ be the minimum size of $A\subseteq\{0,\ldots,N\}$ with every distance from 1 to $N$ represented. A ruler is nonempty, including when $N=0$. The proposed answer to the [pinned question](lean/upstream/170.lean.txt) is

$$
c=\lim_{N\to\infty}F(N)/\sqrt N
 =m_* =a+\int_b^1 h(t)\,dt .
$$

Page 1 of the note gives the equations, support and polynomial window in full. They select one triple $(a,b,h)$. The equations do not use a ruler, an extremum over measures or a string of digits. The mass has the separate enclosure

$$
|m_*-1.5610178211032992034381358678503554035819193|<3.2\,10^{-43}.
$$

The **square** starts $2.43677663780209183593\ldots$. The unconstrained problem allowing marks outside the interval is different.

## Five minutes to the crucial inequality

1. **Page 1.** Read the definition. Run `python3 -IB checks/quintic.py` with standard Python. The polynomial and plateau printed there, combined with an atom at zero and rescaled, give $c^2<2.4373$. See Appendix K and the unconditional [Lean proof](lean/Ruler170/QuinticBound.lean). This elementary witness is independent of the optimality argument.
2. **Page 2.** Check the two directions of Proposition 2.6. A positive measure on $[0,1]$ is feasible if its difference distribution dominates length on $[-1,1]$. The least feasible mass is $c$. The proposed measure $a\delta_0+h(t)\,dt$ is feasible, so $c\le m_*$. The reverse inequality is the main issue.
3. **Page 3.** Sum the three rows for any competitor of mass $M$ with $M^2\le2.43677664$. The remaining coefficient of $q$ is at least $0.0252-0.010-0.004416-0.01001=0.000774$. The same projections occur in all three rows. One cancels exactly. This yields $M^2\ge m_*^2$. The [referee's guide](REFEREE.md) identifies precisely what must be verified to use these rows.

For a second elementary check the positive pair differences of $\{0,1,4,6\}$ are $1,4,6,3,5,2$. Three marks give at most three pairs, hence $F(6)=4$.

## Reproduce the calculation

Use a fresh checkout. The following commands assume CPython 3.12 and a compiler supporting C11 and 128-bit integers. All output goes outside the checkout.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB checks/quintic.py
python3 -IB checks/regroup.py --check lean/checks/ReadPairs.expected
python3.12 -m venv ../numeric-env
py=../numeric-env/bin/python
"$py" -m pip install --require-hashes --only-binary=:all: -r certificates/requirements.txt
"$py" -IB constant.py --digits 40
"$py" -IB checks/precision.py --controls
"$py" -IB checks/fast.py --report ../short-record
"$py" -IB checks/fast.py --check-report ../short-record
"$py" -IB checks/fast_controls.py ../short-record
```

The standalone calculation of the mass needs only [constant.py](constant.py), NumPy and python-flint. It has no access to the lower-bound proof. The 18-stage calculation uses trial coefficients and multipliers in a new directory. Its 113 declared inputs exclude the old numerical bounds. The [longer reproduction](REPRODUCIBILITY.md) checks the original 163 steps and their auxiliary calculations.

## What the proof assistants check

* [The limit](lean/Ruler170/Limit.lean), [attainment](lean/Ruler170/Attainment.lean), [the prefix](lean/Ruler170/Prefix.lean) and [the polynomial trial](lean/Ruler170/QuinticBound.lean) are unconditional. `Erdos170.erdos170.minimum` is a minimum over **all** feasible positive Borel measures, including measures with atoms. `Erdos170.erdos170.prefix` proves $\lfloor100c\rfloor=156$ and computes the earlier series' first two signed digits without enumerating its arrays. [Balanced.seven](lean/Ruler170/FastSigns.lean) gives the first seven signs `− 0 0 + 0 0 0` by an improved one-sided error bound.
* `Erdos170.erdos170.by_equations` identifies $c$ with the unique mass **given** fixed trial tests, the two implications for lists of at most 1,062 points per measure and the analytic block tests. `series_by_equations` gives a new signed expansion with an explicit tail bound. `analytic_value` adds the fine table and equality cases. See the [types and exact input predicates](lean/LEAN.md).
* [The rule of thirds](lean/Ruler170/Thirds.lean) uses one rational approximation to recover an exact numerator at index $n$ or $n+1$. [The block theorem](lean/Ruler170/Regroup.lean) applies to any such approximations. The equations supply them in `Erdos170.erdos170.regroup`. The [finite tests](lean/Ruler170/FinitePairs.lean) include the original arithmetic definition of $u_{135}$ and $u_{327}$. In parallel, a separate signed expansion yields 331 individually certified digits. A double block gives a weighted sum of two earlier signs. [The individual test](lean/Ruler170/Availability.lean) can recover at least two signs in every run of four consecutive signs of the earlier series, given sufficiently accurate approximations. It gives 275 of the first 321 signs with the fine interval as input.
* The paper and the certificate programs establish the inputs to those implications. This part requires mathematical review. A successful kernel replay establishes the stated implications with their hypotheses intact.

All new results are proposed for review. The [reproduction guide](REPRODUCIBILITY.md) separates local tests, the historical public CI and the unrun workflows of this edition.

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

| Local or public edition | Scope |
|---|---|
| [R1, 5ufz4q](https://erdosproblemaday.com/submission/5ufz4q) | Earlier series and reduction. Superseded, evaluated as partial. |
| [R2, frwc5c](https://erdosproblemaday.com/submission/frwc5c) | [Short170](https://github.com/jrusakie/erdos-170/tree/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Short170), direct series and formal comparison. Evaluated as partial. |
| Local analytic draft | Integral equations, global comparison and original certificate archive. |
| This edition | Full proposed identification, independent checks, added formal implications, signed series with polynomial bit cost and a guide to the remaining human review. |

## Author contributions and use of AI

Juan Rusakiewicz Serna directed the research and set the verification priorities. [Section 12.6](paper/constant.pdf#page=71) describes the use of AI in developing the proofs, software and manuscript. The [project notice](NOTICE) identifies the contributions to individual results.

[Lean credits](lean/NOTICE.md) · [Rights](LICENSE) · [Citation](CITATION.cff)
