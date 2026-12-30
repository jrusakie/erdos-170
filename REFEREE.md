# A five-minute route to the proposed equality

The first three pages of the [short note](paper/brief.pdf) fit the initial five minutes. Checking the proof takes longer. Here is where to spend that time.

### Minute 1 · What is the number?

Read [page 1](paper/brief.pdf#page=1) and [Theorem 1.1, p. 3](paper/constant.pdf#page=3). The polynomial sets a window for the integral equations. It has a second use as a small example. From the package root run

```sh
python3 -IB checks/quintic.py
```

The four rows should give `1000104 999899 999942 999990`. On each row the autocorrelation plus the interaction with the atom is a polynomial of degree at most eleven. Check the third row by integrating the quintic up to $1-t$ and multiplying by $1.5959$. [Proposition K.2, p. 216](paper/constant.pdf#page=216) explains how 48 nonnegative coefficient tests give $c^2<2.4373$. For a second computation see [the primitive](lean/Ruler170/QuinticPolynomial.lean), [the four signs](lean/Ruler170/QuinticSigns.lean), [the integral](lean/Ruler170/QuinticIntegral.lean) and [the unconditional conclusion](lean/Ruler170/QuinticBound.lean). The independent older integer example is in [Proposition K.1, p. 215](paper/constant.pdf#page=215). Neither bound identifies the optimum.

### Minute 2 · What is minimized?

Read [page 2](paper/brief.pdf#page=2) and [Proposition 2.6, p. 11](paper/constant.pdf#page=11).

* An optimal ruler of span $N$ yields a measure on the unit interval. Its difference distribution in the limit dominates Lebesgue measure. Thus the infimum of feasible masses is at most $c$.
* For every feasible measure of mass $M$ and every $\varepsilon>0$ the transfer gives arbitrarily large spans with $F(N)^2/N\le M^2+\varepsilon$. A separate all-spans argument gives convergence. Together these yield $c\le M$. [Appendix R, p. 242](paper/constant.pdf#page=242) also gives a direct proof using both signs of each difference.
* Weak compactness gives attainment. The identification with the restricted Google statement includes $N=0$ and truncated subtraction. See [Lemma 2.2, p. 9](paper/constant.pdf#page=9) and the formal [bridge](lean/Ruler170/Limit.lean).

### Minute 3 · Why does the proposed mass give the upper bound?

On the same page read the paragraph about the proposed measure. The equations give equality of the density constraint for $b\le t\le1$. For $t<b$, [Lemma 3.4, p. 17](paper/constant.pdf#page=17) gives monotonicity and [Proposition 3.5, p. 17](paper/constant.pdf#page=17) proves domination. That covers the entire interval, including small lags. The atom of the autocorrelation at zero is positive.

The solution is selected inside an explicit window. [Theorem 3.1, p. 15](paper/constant.pdf#page=15) and [Theorem M.1, p. 222](paper/constant.pdf#page=222) prove existence, uniqueness there and an error bound. Check `python3 -IB constant.py --digits 40` in the pinned environment. The quantity it evaluates is the stationary mass. Identifying that number with the minimum needs the next two steps.

### Minute 4 · Which competitors need to be ruled out?

[Page 3](paper/brief.pdf#page=3) starts with the cutoff $M^2\le2.43677664$. The upper endpoint for $m_*^2$ is smaller, so larger masses are harmless. Below the cutoff, [Theorem 4.1, p. 21](paper/constant.pdf#page=21) places the measure or its reflection in one of 12 boxes. The two orientations must be covered before assuming a large atom-like concentration at the left. [Proposition C.10, p. 104](paper/constant.pdf#page=104) and [Proposition O.3, p. 234](paper/constant.pdf#page=234) give the split rules. The check in [Certificate C14, p. 112](paper/constant.pdf#page=112) uses 64 input archives of multipliers.

Read [Lemma 5.3, p. 27](paper/constant.pdf#page=27) for the subsequent split. The front is $[0,1/20)$, so an atom at $1/20$ stays to the right. After the front is removed the lag interval $[b,1]$ retains its left endpoint. The singular part on this interval belongs in the excess measure. These choices matter for the payment from the nonnegative slack.

### Minute 5 · Do the three payments add up?

On page 3 sum the three rows using the **same** kernel and projections. With $\gamma\le0.004416$ the coefficients of $q,X,Y$ are at least $0.000774,0.2,0$. In the middle variance range,

$$
0.2086-5.70(0.00021847)=0.207354721>0.20735 .
$$

At zero variance one needs the unsmoothed estimate $1.906\alpha^2$. The left side of the final comparison equals $(M^2-m_*^2)/(2m_*)$. This proves $M\ge m_*$ once the three rows are available. See [Section 10, p. 54](paper/constant.pdf#page=54) and [Proposition 10.2, p. 59](paper/constant.pdf#page=59). The elementary summation uses no decimals of the answer.

## A deeper audit

Read these parts backwards from their use on page 3. This is the recommended order for checking the external steps of the proof.

| Question | Where to test it |
|---|---|
| Is one choice of parameters legal for all three rows, including thresholds? | [Appendix N.2, p. 230](paper/constant.pdf#page=230), [Proposition P.1, p. 236](paper/constant.pdf#page=236), [assembly.py](checks/assembly.py) |
| Does the charge include the diagonal and every atom? | [Proposition 5.4, p. 29](paper/constant.pdf#page=29), [Lemma 5.6, p. 31](paper/constant.pdf#page=31), [Appendix D.9, p. 123](paper/constant.pdf#page=123) |
| Is the cluster inequality uniform across the whole kernel mixture? | [Theorem 8.1, p. 45](paper/constant.pdf#page=45), [Lemma G.18, p. 176](paper/constant.pdf#page=176), [Appendix P, p. 235](paper/constant.pdf#page=235) |
| Is projecting to 1,416 cells legitimate? | [Appendix Q.3, p. 239](paper/constant.pdf#page=239), [Appendix F.8, p. 153](paper/constant.pdf#page=153), [Certificate C25, p. 156](paper/constant.pdf#page=156) |
| Do pointwise translated inequalities give the gap and excess contributions for general measures? | [Theorem H.16, p. 195](paper/constant.pdf#page=195), [Appendix N.3, p. 231](paper/constant.pdf#page=231), [Theorem I.8, p. 210](paper/constant.pdf#page=210) and [Theorem I.7, p. 209](paper/constant.pdf#page=209) |
| Is the claim an exact value, and can it be read to arbitrary precision? | [Theorem 11.3, p. 64](paper/constant.pdf#page=64), [Appendix M.4, p. 225](paper/constant.pdf#page=225), [Theorem M.2, p. 227](paper/constant.pdf#page=227). The 331-digit test is a finite consequence. |
| Which parts are actually formal? | [Lean guide](lean/LEAN.md), [declaration types](lean/checks/Show.expected), [claim matrix](CLAIMS.md) |

## A direct response to the earlier review

[frwc5c](https://erdosproblemaday.com/submission/frwc5c) asked whether the earlier integer formula could deliver even the first few terms. Try the following without the numerical packages.

```sh
python3 -IB checks/regroup.py --check lean/checks/ReadPairs.expected
```

For the smallest case take $q=1.56075$. The third step skips index 3 and lands at $(4,25)$. By itself this gives $2d_2+d_3=1$. The stronger [Theorem S.1, p. 247](paper/constant.pdf#page=247) and [Proposition S.2, p. 248](paper/constant.pdf#page=248) actually give $u_3=12$ and settle the two signs individually. The first seven are proved in [FastSigns.lean](lean/Ruler170/FastSigns.lean) without analytic data.

The other two inputs use the equality with the stationary mass. At 100 places, [Theorem M.3, p. 228](paper/constant.pdf#page=228) and [Theorem S.3, p. 248](paper/constant.pdf#page=248) give two ways to read the old formula. All 327 terms are covered in 220 exact block sums. A separate rule determines 275 individual signs in the first 321 positions. The 331 signs of [Theorem M.2, p. 227](paper/constant.pdf#page=227) are for the new expansion. To distinguish these tests, compare [the signed rule](lean/Ruler170/Expansion.lean), [the block endpoints](lean/Ruler170/FinitePairs.lean) and [the individual readings](lean/Ruler170/Availability.lean).

## Kernel boundary

The Lean default target is [Erdos170](lean/Erdos170.lean). Start with `Erdos170.erdos170` in [Limit.lean](lean/Ruler170/Limit.lean), then `Erdos170.erdos170.minimum` in [Attainment.lean](lean/Ruler170/Attainment.lean).

`Erdos170.erdos170.by_equations` is the bridge from the older answer to the new one. It requires the trial tests, the localization implications and the analytic block tests. The last two inputs are spelled out in [Branches](lean/Ruler170/Branches.lean) and [PointwiseBound](lean/Ruler170/PointwiseBound.lean). In particular the block input still quantifies over measures and whole parameter ranges. Inspect it before interpreting the kernel counts. The separate theorem `Erdos170.erdos170.analytic_value` adds precision and the equality cases.

For isolated short and long runs see [REPRODUCIBILITY.md](REPRODUCIBILITY.md). The [comparison table](PRIOR-WORK.md) credits the anonymous proof, the prior reductions, numerical results and limits of earlier methods.
