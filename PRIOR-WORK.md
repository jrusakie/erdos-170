# What the earlier results determine

Comparison made on 27 December 2026. For a ruler of span `N` all marks must be in `{0,…,N}`. Write `c` for the limit of `F(N)/√N` and `B` for the infimum of the **squared** masses of positive measures supported on `[0,1]` whose autocorrelation dominates length on `[-1,1]`. Our [reduction](lean/Ruler170/Attainment.lean) gives an attained minimum and `B = c²`. All changes of units in the first table use this fact. The displayed decimal bounds keep their direction when shortened.

“Read” means that the cited text, source declaration or review was checked for the stated comparison. It does not certify the other author's proof. The [Lean verification guide](review/README.md) and [numerical guide](REPRODUCIBILITY.md) describe the checks for this edition. None of the numerical bounds in the table is a hypothesis of the optimality argument.

## Selected bounds in squared units

| Source and locator | Statement in comparable units | Check and qualification |
|---|---|---|
| Rédei–Rényi (1949), pp. 385–389, and Leech (1956), pp. 160–169 | `c² ≥ K₀ = 2 − 2 min sinc = 2.43446725642244…` | Via [Bernshteyn–Tait, p. 1, Thm. 1.2](https://arxiv.org/pdf/1901.09411v2#page=1) on the unrestricted problem and [the Lean proof of the older bounds](https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/f3043aeea679b12dae5f447c0b11adab07bbde77/FormalConjecturesProofs/Erdos170RulersFC.lean#L1196). The original articles were not independently checked. |
| Wichmann (1963), pp. 465–466 | `c² ≤ 3` | Via the [explicit recipe](https://blog.wolfram.com/2020/02/12/hitting-all-the-marks-exploring-new-bounds-for-sparse-rulers-and-a-wolfram-language-proof/), [anonymous paper](lean/upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf) p. 22 and [lines 1713–1776 of the formalisation](https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/f3043aeea679b12dae5f447c0b11adab07bbde77/FormalConjecturesProofs/Erdos170RulersFC.lean#L1713). The original note was not independently checked. |
| [Bernshteyn–Tait](https://arxiv.org/pdf/1901.09411v2#page=2), Thm. 1.3 | `c² ≥ K₀ + ε` for some `ε > 0` | Read. Their theorem is for unrestricted sets, hence also for restricted sets. Their numerical discussion is separate. |
| [Anonymous](https://zenodo.org/records/24646267), Thm. 1, pp. 1, 5–6 | `c² ≤ 374/125` | Read. Arbitrarily large spans suffice by convergence. The unrounded estimate on p. 6 is smaller. |
| [Eriksson, first construction](https://github.com/lluiseriksson/erdos-170-sparse-rulers/blob/78466a7a3ed5cccfafe17f931e53a379cf41af1a/paper/main.pdf), Thm. 2, p. 2 | `c² ≤ 73/25` | Read. Same inference from arbitrarily large spans. |
| [schulzee](https://github.com/schulzee/sparse-rulers-170/blob/58beaeb91ed95faf9099458a6dcb3215257ecab5/paper/sparse_rulers.pdf), v1.1, Thm. 1.1, p. 2 | `c² < 2.648747012` | Read. This is sharper than the rounded number in the abstract. |
| [Eriksson, transfer](https://zenodo.org/records/24731489), Thms. 1.2, 1.4 and Cor. 1.3, pp. 3–5 | `B = c² ≤ 2.4374156320573504` | Read. The transfer uses a finite profile. Cor. 1.3 identifies the attained infimum on paper. |
| [Garman](https://zenodo.org/records/24693372), `solves/erdos-170-variational-24367/paper.pdf`, Thm. 1, p. 2 | `2.434467256422 ≤ B < 2.4367769565624161` | Read the archived paper. The upper endpoint there is a rational number, used exactly below. |
| [Anonymous](lean/upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf), Thms. 7.1, 7.4, pp. 15, 20–21 | `K₀ + 1/20000 < c² < 2.436776639415567` | Read. The upper endpoint is (7.1). We did not rely on the numerical certificate from that section. |
| [Uyar](https://zenodo.org/records/24852178), Thm. 1.1(3), p. 2 | `c² ≥ 2.43470` | Read. The strict inequality for every finite span gives a weak limit inequality. Part (1) is for unrestricted bases. |
| [Patel](https://zenodo.org/records/25162109), Thm. 1, p. 1 | `c² ≥ 2.43471` | Read. Same distinction between the finite and limiting inequalities. |
| [Castro Puertas v1](https://hexagonmath.org/2612.03517v1), 17 Dec., Thm. 1, pp. 1, 9–11 | `2.4361 < c² < 2.436776637802093` | Read. Includes the comparison giving the upper endpoint. |
| [Iansen](https://zenodo.org/records/25358315), Props. 1–3 and repair, pp. 2–4 | `B < 2.436776637849819` | Read. The last figure uses the explicit repair on p. 4. The transfer is a separate dependency. |
| [Iansen](https://zenodo.org/records/25395960), Thm. 1, p. 1 | `B > 12181/5000 = 2.4362` | Read. Also a direct strict inequality for each positive span. |
| [Castro Puertas v2](https://hexagonmath.org/2612.03517v2), 20 Dec., Thm. 1, (1) and Section 7, pp. 1–2, 12–14 | `2.43625 < c² < 2.436776637802093` | Read. The stronger lower endpoint `1949/800` is from v2. The upper comparison is unchanged. |
| [Martini](https://github.com/rolottr/erdos-170-sparse-rulers/blob/46529002aa9eb167ed71b7ffe0e2e73f70f68da8/Solution.lean#L31), `Packed.numerical` | `c² < 2.436776638248336` | Read the exact rational inequality conditional on convergence. `Packed.frequentBound` separately gives arbitrarily large spans. [9yx3u8](https://erdosproblemaday.com/submission/9yx3u8) was verified as an upper bound. Only the packing method is reused here, with new data. |
| [This edition](paper/constant.pdf), main theorem, Sections 3, 10–11 | `c² = m_*² = 2.43677663780209183593…` | Theorem 1.1 identifies `c` with `m_*`. Lean proves the characterization without external numerical hypotheses. The analytic proof uses separate estimates. Theorem 11.1 certifies the decimal enclosures. |

The endpoint comparisons above are small enough to check with the standard library. Run the following in the [numerical environment](REPRODUCIBILITY.md).

```sh
M=1.5610178211032992034381358678503554035819193
python3 -IB constant.py --digits 100 --claim "$M" 3.2e-43 > ../digits100.log
python3 -IB checks/literature.py ../digits100.log
```

The second command brackets the stationary point of sinc by Taylor inequalities, converts exact fractions, checks the printed table, compares both ends of the interval for `m_*²` to the earlier bounds and checks the reciprocal comparison below. It rejects a one-unit inward rounding of Martini's bound and a one-unit change to Du's numerator.

## The equality problem

| Work | What is supplied | How it is used |
|---|---|---|
| [Erdős and Gál](https://users.renyi.hu/~p_erdos/1948-09.pdf), pp. 1155–1157 | Existence of the restricted limit. | Read. With `M = N − (n+1)m` the display after (5) misses a block of length `m`. The anonymous paper p. 7 identifies this. The fresh Lean proof covers the whole tail. |
| [Niedzielski](https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/f3043aeea679b12dae5f447c0b11adab07bbde77/FormalConjecturesProofs/Erdos170RulersFC.lean#L1784) | `Erdos170.erdos170.existing_bounds` in the work cited by Formal Conjectures. | Read. This target binds an existential witness between the classical bounds. The question asks for its value. |
| [Chen and Gu](https://arxiv.org/pdf/2610.18888v1#page=7), (2.1), (5.4)–(5.6), Prop. 5.2 | The compact relaxation, `liminf F(N)²/N ≥ B` and `B ≤ 2.43677793398503`. | Read. These two inequalities alone make no comparison between `c²` and the last decimal. The atom and gap are visible in their construction. |
| [Anonymous, v2dery](https://erdosproblemaday.com/submission/v2dery), Thms. 1.1, 5.1, 6.1, pp. 2, 6–7, 9–13 | Transfer, all spans, attainment, effective series in the reciprocal squared normalisation. | The review could not build the transfer. This edition checks all 50 printed hashes and builds 25 recovered modules and the new development. The archived [full series](lean/upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf) and its numerical checks are separate. See [the scope of the build](review/README.md). |
| [jgabel27 and Codex](https://github.com/lefttosolve2/open-math-agents/blob/b53502fada92950b4d4c569b907864366d2627b4/proofs/Erdos170.erdos170.lean#L701), [PR 275340](https://github.com/lefttosolve2/open-math-agents/pull/275340) | `OMA.answer` and `OMA.solution` give a square root of 16 minus a series of improvements from finite arrays. | Read the definitions and final declaration. No rebuild or inference that the small digits are cheap. |
| [R1, 5ufz4q](https://erdosproblemaday.com/submission/5ufz4q) and [R2, frwc5c](https://erdosproblemaday.com/submission/frwc5c) | The first review refers to the second. The second accepted the signed-digit proof and found the first search impractical. | The earlier Lean expression remains a valid formula for the limit. The new answer uses no term of that series. |
| [jartox11](https://github.com/jartox11/erdos-mining/blob/2b2881c8dcc89e4c88441c77bbfa65be91ea5c0f/problems/170/WRITEUP.md), Prop. 1 and Thm. 2, [c4ndx9](https://erdosproblemaday.com/submission/c4ndx9) | A bound for the relaxation requiring coverage **in expectation**. | Read and reran the integer checker for the supplied certificate. The 52 cells, 402 components and 537 nodes give `U ≤ 2.434928041864`. This limits the specified linear inequalities. It is not a bound `c² ≤ U`. |
| [Yang and Liao](https://www.sciengine.com/doi/pdf/C09935577A044270AB80F1A050CE95D7#page=7), Thm. 1.3 and (4.3)–(4.5) | A claim `d* > 2.4421` for **unrestricted** difference bases. | Read the original Chinese text and the anonymous discussion in Section 7.5. Since `D(N) ≤ F(N)`, the claim conflicts even with [our small independent witness](lean/Ruler170/Witness.lean). Appendix K examines the inference about the convolution factor under specified interpretations. No general statement about all signed factors is needed. |
| [Leibrand](https://zenodo.org/records/25648769), pp. 1–2 | A two-set problem on a grid and a high-dimensional limit for one set at fixed side length. | Read. These use different parameters from the one-dimensional limit here. |

## The constant without a support restriction

For the Barnard–Steinerberger problem on the whole line, write `C_1c` for the supremum of the minimum autocorrelation on `[0,1]` divided by the squared integral of a nonzero nonnegative integrable function. Smoothing a feasible measure and rescaling gives `C_1c ≥ 1/B`, as proved in Section 1. The reverse implication is unavailable. A lower bound for `C_1c` alone cannot be turned into an upper bound for `B`.

| Source | Result compared here |
|---|---|
| [Nussbaum](https://www.numdam.org/item/ASNSP_1980_4_7_3_375_0.pdf#page=2), (0.1) | The quadratic equation with lower integration endpoint zero, after a change of variables, division by `a` and removal of the free boundary constraint. |
| [SeanSagait](https://github.com/SeanSagait/c1c-autocorrelation-certificate/tree/308005a40a6df640b4f2124ef7d812522b792f42), Claim and Construction | The spike, gap, active-lag equation and a numerical profile computation. We read the description, not a reconstruction of its optimisation. |
| [Berg](https://zenodo.org/records/24658396), `paper.tex`, main theorem | The piecewise-linear lower certificate `C_1c ≥ 0.410378188538`. |
| [Seelman](https://github.com/Aspect5/teorth-certificates/tree/d8a4994157dad6bcf79aab190815129fef6f3cca), `1c-lower-one-spike` | Degree-28 certificate. The stated lower bound starts `0.41037819572251545662095970544342518574364`. We compared the statement only. |
| [Du](https://github.com/math-optimization-problems/c1c-barnard-steinerberger-constant/blob/29089e095ad5f74eb3a5d4824957a6d380526beb/lower-bound-lean/Solution.lean#L1727), `AdmissibleC1c` and `C1cLB.c1c_lower_bound` | For every admissible constant, the lower bound is `410378195722515456620959705443425185743805 / 10^42`. Read the source, without rebuilding that development. This is the 42-place truncation of `1/m_*²`. |

For measures supported on the unit interval, this paper proves the **global** lower bound, isolates the stationary solution in the specified window and characterizes equality and stability. Global optimality is the content of Theorem 1.1. It does not follow from a numerical profile or from the agreement of its mass with earlier bounds.

## Audit note on the anonymous series and transfer

There are three different series in this comparison. Normalizing them before comparing their algorithms matters.

**1. The anonymous polynomial.** In [the printed listing, p. 144, lines 125–157](lean/upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf#page=144), read `SparseRulers.PolynomialFormula.ruler_minimum_exact` backwards to `exact_series`, `truncation` and `coefficient_eq`. Write $S_t$ for `coefficient t`. The parameters are $m=2t^3$, $k=m-2t+1$ and $L=(mt)^2$. One forms the polynomial of `PolynomialFormula.polynomial` by extracting the coefficient of order $L$ in a finite product of truncated exponential polynomials. Take its $L$-th power, weight each monomial coefficient by the product of the factorials of its exponents, and sum over degree $2L^2$. If this sum is $A$, then

$$
S_t=\frac{m}{L}\left(\frac{(m-1)!\thinspace A}{(2L^2+m-1)!}\right)^{1/L}.
$$

The inputs are integers and rational polynomial operations, followed by a positive algebraic root. The root can be enclosed by rational bisection. No minimizer, ruler data, uncomputed limit or numerical guess occurs in the coefficient. For $t\ge2$ the error certificate is

$$
S_t-4/t\le 1/c^2\le S_t+3/t .
$$

The initial value $S_1$ plus the series of consecutive dyadic differences therefore sums to $1/c^2$. After the first difference the terms are bounded in absolute value by $6\cdot 2^{-j}$ for the difference from $2^j$ to $2^{j+1}$. The inverse square root returns $c$. Even a rough bound $1\le c\le2$ suffices for an explicit conversion. Clip an approximation to $S_t$ of error $\delta$ to $[1/4,1]$. Clipping cannot increase its distance to $1/c^2$. The derivative of the inverse square root has magnitude at most 4 there, so the resulting error in $c$ is at most $16/t+4\delta$ before final root rounding. These estimates prove computability. They give no practical way to generate the large polynomials.

The printed `SparseRulers.lean` alone does not build this theorem. The original Lake configuration names a second library, `ExactConstant`. The [archived Lean 4.24 build](https://github.com/jrusakie/erdos-170/blob/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Ruler170/evidence/424/build.log#L30-L60) explicitly includes `PolynomialFormula` and `ExactConstant`. See the [original theorem and axioms](https://github.com/jrusakie/erdos-170/blob/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Ruler170/evidence/424/roots-axioms.tsv#L53-L56) and [earlier replay](https://github.com/jrusakie/erdos-170/blob/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Ruler170/evidence/424/audit.log#L52-L55). Those records concern 55 modules with the previous additions. The present 4.36 proof checks all 50 printed files against their digests, recovers the 25 it imports and does not rely on that alternative terminal theorem. The anonymous Sage bounds have no role in the exact identity or the new digits.

**2. The integer series of the earlier editions.** The current `Erdos170.erdos170.rational` also displays the anonymous integer-grid series with initial index 2. The earlier definition `Erdos170.erdos170.answer` uses a [different integer rule](lean/Ruler170/Algorithm.lean) and [direct signed expansion](lean/Ruler170/Digits.lean) for $c$. The prefix proof avoids the exhaustive search. The earlier error bound and a frequency estimate suffice for the first two signed digits. [Appendix S](paper/constant.pdf) improves the grid estimate on one side to quadratic order and proves the first seven signs in Lean. The arithmetic definitions in [frwc5c](https://github.com/jrusakie/erdos-170/blob/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Short170/Short170/Arithmetic.lean#L17-L29) and [this edition](lean/Ruler170/Arithmetic.lean) are unchanged. The proof of positivity has been adapted.

**3. The equation series.** [Appendix M](paper/constant.pdf) derives a different expansion from the equations and gives a polynomial bit bound. The [current answer](lean/Ruler170/FocusQuestion.lean#L60) uses `Ruler170.Exact.Short.answer`. The [determination theorem](lean/Ruler170/FocusDetermination.lean#L63) relates the actual limit, the stationary solution, the expansion and a rational approximation procedure with an error bound at every order. The analysis of the bit cost is on paper. The 100-place table uses an additional calculation. The rule of thirds in Appendix M also evaluates the earlier series in blocks of at most two consecutive terms. It works with any approximation procedure of the stated accuracy.

### Which direction does each construction prove?

* A ruler with $r$ marks and span $N\ge1$ gives a feasible measure of mass $(r+2)/\sqrt{N+1}$. Thus the infimum of feasible masses is at most the limit inferior. In `SparseRulers.Reference` use `measure_of_ruler` and `exists_nearby_feasible`. Appendix L gives a smaller endpoint term in a separate argument.
* `SparseRulers.feasible_to_rulers` starts with **any** feasible measure, allows endpoint atoms and supplies arbitrarily large spans for each fixed error. One must still connect those spans to the full limit. `CyclicBasis.dense_periods` and `Reference.eventually_product` give a bound for every large span from each fixed seed, with a threshold depending on that seed. Thus `Reference.tendsto_ruler_minimum` lets `Reference.rulerConstant_le_mass` apply the transfer in the opposite direction. `Reference.rulerConstant_eq_inf` combines the two inequalities. Appendix R also proves the full limit-superior estimate directly using one last free integer period.
* The identification with the **attained** minimum requires closing the feasible class under weak limits. This is proved in [Attainment.lean](lean/Ruler170/Attainment.lean). Neither inequality above determines the minimizing profile. That is the purpose of the new global comparison.

