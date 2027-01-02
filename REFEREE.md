# A guide to the proof

Theorem 1.1 determines the limit in Erdős problem 170 exactly. The first three pages of the [short note](paper/brief.pdf) give the main argument of the analytic proof. The five steps below follow those pages and lead to the full proofs in the article. The [last section](#the-formal-proof) is a guide to the proof in Lean.

### 1. The number

Read [page 1](paper/brief.pdf#page=1) and [Theorem 1.1, p. 3](paper/constant.pdf#page=3). The polynomial sets a window for the integral equations. It has a second use as a small example. From the package root run

```sh
python3 -IB checks/quintic.py
```

The four rows should give `1000104 999899 999942 999990`. On each row the autocorrelation plus the interaction with the atom is a polynomial of degree at most eleven. Check the third row by integrating the quintic up to $1-t$ and multiplying by $1.5959$. [Proposition K.2, p. 219](paper/constant.pdf#page=219) explains how 48 nonnegative coefficient tests give $c^2<2.4373$. For a second computation see [the primitive](lean/Ruler170/QuinticPolynomial.lean), [the four signs](lean/Ruler170/QuinticSigns.lean), [the integral](lean/Ruler170/QuinticIntegral.lean) and [the unconditional conclusion](lean/Ruler170/QuinticBound.lean). The independent older integer example is in [Proposition K.1, p. 218](paper/constant.pdf#page=218). Both are upper bounds for $c^2$, proved without solving the integral equations.

### 2. The variational problem

Read [page 2](paper/brief.pdf#page=2) and [Proposition 2.6, p. 11](paper/constant.pdf#page=11).

* An optimal ruler of span $N$ yields a measure on the unit interval. Its difference distribution in the limit dominates Lebesgue measure. Thus the infimum of feasible masses is at most $c$.
* For every feasible measure of mass $M$ and every $\varepsilon>0$ the transfer gives arbitrarily large spans with $F(N)^2/N\le M^2+\varepsilon$. A separate argument covers all spans and gives convergence. Together these yield $c\le M$. [Appendix R, p. 245](paper/constant.pdf#page=245) also gives a direct proof using both signs of each difference.
* Weak compactness gives attainment. The identification with the [archived statement](lean/upstream/170.lean.txt) includes $N=0$ and truncated subtraction. See [Lemma 2.2, p. 10](paper/constant.pdf#page=10) and the formal [bridge](lean/Ruler170/Limit.lean).

### 3. The upper bound

On the same page read the paragraph on feasibility. The equations give equality of the density constraint for $b\le t\le1$. For $t<b$, [Lemma 3.4, p. 17](paper/constant.pdf#page=17) gives monotonicity and [Proposition 3.5, p. 18](paper/constant.pdf#page=18) proves domination. That covers the entire interval, including small lags. The atom of the autocorrelation at zero is positive.

The solution is selected inside an explicit window. [Theorem 3.1, p. 16](paper/constant.pdf#page=16) and [Theorem M.1, p. 225](paper/constant.pdf#page=225) prove existence, uniqueness there and an error bound. Check `python3 -IB constant.py --digits 40` in the pinned environment. It evaluates the stationary mass. The next two steps identify that number with the minimum.

### 4. Localization of the competitors

[Page 3](paper/brief.pdf#page=3) starts with the cutoff $M^2\le2.43677664$. The upper endpoint for $m_*^2$ is smaller, so larger masses are harmless. Below the cutoff, [Theorem 4.1, p. 22](paper/constant.pdf#page=22) places the measure or its reflection in one of 12 boxes. The argument covers both orientations before it assumes a concentration of mass at the left. [Proposition C.10, p. 107](paper/constant.pdf#page=107) and [Proposition O.3, p. 237](paper/constant.pdf#page=237) give the split rules. The check in [Certificate C14, p. 115](paper/constant.pdf#page=115) uses 64 input archives of multipliers.

Read [Lemma 5.3, p. 28](paper/constant.pdf#page=28) for the subsequent split. The front is $[0,1/20)$, so an atom at $1/20$ stays to the right. After the front is removed the lag interval $[b,1]$ retains its left endpoint. The singular part on this interval belongs in the excess measure. These conventions are used when the nonnegative slack is charged.

### 5. The sum of the three estimates

On page 3 sum the three rows using the **same** kernel and projections. With $\gamma\le0.004416$ the coefficients of $q,X,Y$ are at least $0.000774,0.2,0$. In the middle variance range,

$$
0.2086-5.70(0.00021847)=0.207354721>0.20735 .
$$

At zero variance the unsmoothed estimate $1.906\alpha^2$ applies. The left side of the final comparison equals $(M^2-m_\ast^2)/(2m_\ast)$. With the three rows this proves $M\ge m_*$. See [Section 10, p. 55](paper/constant.pdf#page=55) and [Proposition 10.2, p. 60](paper/constant.pdf#page=60). The elementary summation uses no decimals of the answer.

## The analytic estimates in detail

The table follows the estimates on page 3 back to their proofs.

| Topic | Proof |
|---|---|
| Common parameters for the three rows, including the thresholds | [Appendix N.2, p. 233](paper/constant.pdf#page=233), [Proposition P.1, p. 240](paper/constant.pdf#page=240), [assembly.py](checks/assembly.py) |
| The diagonal and the atoms in the exact identity | [Proposition 5.4, p. 30](paper/constant.pdf#page=30), [Lemma 5.6, p. 32](paper/constant.pdf#page=32), [Appendix D.9, p. 126](paper/constant.pdf#page=126) |
| Uniform cluster bound over the kernel mixture | [Theorem 8.1, p. 46](paper/constant.pdf#page=46), [Lemma G.18, p. 179](paper/constant.pdf#page=179), [Appendix P, p. 239](paper/constant.pdf#page=239) |
| Projection to 1,416 cells | [Appendix Q.3, p. 243](paper/constant.pdf#page=243), [Appendix F.8, p. 156](paper/constant.pdf#page=156), [Certificate C25, p. 159](paper/constant.pdf#page=159) |
| Integral bounds for the gap and the excess, for general measures | [Theorem H.16, p. 198](paper/constant.pdf#page=198), [Appendix N.3, p. 235](paper/constant.pdf#page=235), [Theorem I.8, p. 213](paper/constant.pdf#page=213) and [Theorem I.7, p. 212](paper/constant.pdf#page=212) |
| Exact value and arbitrary precision | [Theorem 11.3, p. 65](paper/constant.pdf#page=65), [Appendix M.4, p. 228](paper/constant.pdf#page=228), [Theorem M.2, p. 231](paper/constant.pdf#page=231). The 331-digit test is a finite consequence. |
| Results proved in Lean | [Theorems of the article](review/Article.lean), [results and evidence](CLAIMS.md), [selected declarations](review/declarations.tsv), [verification](review/README.md) |

## Reading the earlier series

The automated review of [frwc5c](https://erdosproblemaday.com/submission/frwc5c), dated 25 December 2026, noted that the first search is far beyond any computation and that only $u_0=2$ was evaluated. The following calculation reads the first terms without that search and without the numerical packages.

```sh
python3 -IB checks/regroup.py --check checks/candidates/ReadPairs.expected
```

For the smallest case take $q=1.56075$. The third step skips index 3 and lands at $(4,25)$. By itself this gives $2d_2+d_3=1$. The stronger [Theorem S.1, p. 250](paper/constant.pdf#page=250) and [Proposition S.2, p. 251](paper/constant.pdf#page=251) give $u_3=12$ and settle the two signs individually. The first seven signs are proved in [FastSigns.lean](lean/Ruler170/FastSigns.lean) without external data.

The other two inputs use the equality with the stationary mass. At 100 places, [Theorem M.3, p. 231](paper/constant.pdf#page=231) and [Theorem S.3, p. 251](paper/constant.pdf#page=251) give two ways to read the old formula. All 327 terms are covered in 220 exact block sums. A separate rule determines 275 individual signs in the first 321 positions. The 331 signs of [Theorem M.2, p. 231](paper/constant.pdf#page=231) are for the new expansion. See [the signed rule](lean/Ruler170/Expansion.lean), [the block endpoints](lean/Ruler170/FinitePairs.lean) and [the individual readings](lean/Ruler170/Availability.lean).

## The formal proof

1. **The question.** Compare the [original question](lean/upstream/170.lean.txt) with [the formalization](lean/Ruler170/FocusQuestion.lean#L64). `minimum_eq` holds by reduction, the value is defined separately, and the limit is taken over all spans. In [`value_slot`](lean/Ruler170/FocusQuestion.lean#L74) the same variable is the limit and the value given by the equations.
2. **The determination.** Read [the identification](lean/Ruler170/FocusDetermination.lean#L42) and [the minimizers](lean/Ruler170/FocusDetermination.lean#L63). Feasibility is a hypothesis on the competitor in the comparison. The proof constructs a feasible profile, gives the lower bound for all competitors and isolates the equality cases. The reflection is a different measure with the same mass.
3. **The arithmetic inside Lean.** Follow [the residual estimates](lean/Ruler170/JetResult.lean#L22), [the cover](lean/Ruler170/FocusCanopy.lean#L291) and [the final rational interval](lean/Ruler170/RapidAmount.lean#L23). The error bound on [the total calculation](lean/Ruler170/FocusDetermination.lean#L58) holds for each input order. The bound on a decoded rational output requires successful decoding.
4. **The results of the article.** [Article.lean](review/Article.lean) states 16 results with the hypotheses printed in the article and proves them from the project.

The [matrix](CLAIMS.md) also lists implications with external inputs, including `by_equations` and `analytic_value`. They are separate from the proof above. The [independent numerical tests](REPRODUCIBILITY.md#full-numerical-archive) address the printed estimates, including the finer intervals in the article.

The [verification guide](review/README.md) describes the three exported graphs, the tests of altered statements and proofs and the five records. The [comparison table](PRIOR-WORK.md) credits the anonymous transfer, the earlier reductions and the numerical results.
