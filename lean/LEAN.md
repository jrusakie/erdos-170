# The Lean development

The project uses Lean 4.36.0. [Erdos170.lean](Erdos170.lean) is the default entry point. Its import [Ruler170.Attainment](Ruler170/Attainment.lean) brings in [Ruler170.Limit](Ruler170/Limit.lean) and the analytic development. The first map below concerns **unconditional theorems**. The second gives the hypotheses of the sharper results.

## The question and unconditional conclusions

The [unchanged Google DeepMind source](upstream/170.lean.txt) has SHA-256 `83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011`, from [this revision](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/170.lean). It asks for a real number. Its separate `existing_bounds` theorem is weaker. Three holes in that external file mark an answer, the target theorem and the older bounds. The build supplies all three in `Ruler170.Limit`. The question file is used separately in the comparison stage.

```lean
-- In namespace Erdos170
lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer)
theorem erdos170.minimum : IsLeast feasibleMasses erdos170.answer
```

1. **The limit.** `Erdos170.erdos170` identifies the limit with [a series](Ruler170/Digits.lean) based on [integer coefficients](Ruler170/Algorithm.lean). `Erdos170.erdos170.effective` gives the error `|numerator n / 2^n − answer| < 2^(-n)` in real arithmetic. The finite integer searches underlying that definition are enormous.
2. **Attainment.** `Erdos170.erdos170.minimum` proves the minimum over finite positive Borel measures concentrated on `[0,1]` with autocorrelation dominating Lebesgue measure restricted to `[-1,1]`. It includes atoms. In particular a separate argument is needed to specify the minimizing measure.
3. **A prefix.** [Erdos170.erdos170.prefix](Ruler170/Prefix.lean) proves `1.56027794204 < answer < 1.563`, `⌊100·answer⌋ = 156`, initial numerator 2 and signed digits −1, 0. This uses a rational frequency estimate and a packed upper witness. No numerical certificate external to Lean is a premise here.
4. **An elementary upper trial.** [Erdos170.erdos170.quintic](Ruler170/QuinticBound.lean) uses the polynomial window that appears on the first page of the paper. Its rescaled measure gives `answer^2 < 2.4373`. The [primitive identities](Ruler170/QuinticPolynomial.lean), [nonnegative polynomials](Ruler170/QuinticSigns.lean), [integration with jumps](Ruler170/QuinticIntegral.lean) and [measure comparison](Ruler170/ReferenceMeasure.lean) have no numerical file as a premise.

5. **Exact earlier blocks.** [Regroup.six_blocks](Ruler170/FinitePairs.lean) gives $u_4,u_5,u_6,u_7=25,50,100,200$ respectively, $2d_2+d_3=1$ and $d_4=d_5=d_6=0$. The arithmetic definitions are those of [Short170](https://github.com/jrusakie/erdos-170/blob/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac/Short170/Short170/Arithmetic.lean). [The local copy](Ruler170/Arithmetic.lean) includes the proofs that these numerators and digits are the ones in this project.

6. **Seven individual signs.** [Balanced.seven](Ruler170/FastSigns.lean) gives $u_3=12$ and the first seven signs `− 0 0 + 0 0 0`. [LowerGrid](Ruler170/LowerGrid.lean) proves $1-1/t^2\le(A_t+3/t^2)c^2$ for the original coefficient at every $t\ge2$. The proof [interpolates the windows](Ruler170/TentOverlap.lean), [integrates the resulting bound](Ruler170/TentMeasure.lean) and [rounds the cumulative masses](Ruler170/CorrelatedRound.lean). It allows atoms. This estimate improves one side of the finite grid error to quadratic order.

### Recovering the reviewed series

[Regroup.old](Ruler170/Regroup.lean) takes any approximation sequence with errors below $2^{-n}$. A step uses one approximation and [two rational comparisons](Ruler170/Thirds.lean). It gives the next earlier numerator or the one immediately after it. The assertion `Old` explicitly includes the original `Arithmetic.u` and `Arithmetic.delta` as well as `numerator` and `digit`. The next block is exactly one or two consecutive terms. It need not reveal both individual signs. [Regroup.same](Ruler170/SameTerms.lean) proves agreement at the same positions with the second signed series.

The application to arbitrary precision depends on the specified external tests. [ReadPairs.lean](checks/ReadPairs.lean) evaluates the selection rule in Lean over rationals. A [second implementation](../checks/regroup.py) checks all 318 resulting states. The [asymmetric test](Ruler170/Spacing.lean) also recovers individual numerators at selected positions. [Availability](Ruler170/Availability.lean) bounds the omissions in every four consecutive positions, at most one numerator and at most two signs. Another 452 rows compare the two implementations with the same two input intervals. `read135` and `read327` below prove the two last numerators by direct inequalities as well. The commands to reproduce the [output](checks/ReadPairs.expected) from a built project are

```sh
lake env lean --run checks/ReadPairs.lean
python3 -IB ../checks/regroup.py --check checks/ReadPairs.expected
```

### Matching the problem, including the edge cases

* `Erdos170.PerfectRuler` tests every member of `Finset.range (N+1)` by natural subtraction. At zero its extra requirement is exactly nonemptiness. Domain restriction comes from `PerfectRulersLengthN`, a filter on the powerset of this same range. The full range proves the set of cardinalities nonempty.
* `coverage_eq`, `domain_eq` and `minimum_eq` in `Erdos170` link the predicate, family and minimum to `SparseRulers.Reference`. The lemma `membership` spells out positive distances and nonemptiness. By `zero_only` the only ruler for zero is `{0}`, so `at_zero` gives `F 0 = 1`. The real quotient at zero has Lean's usual totalized value and never affects `atTop`. The theorem `endpoints` includes both endpoints for every span.
* `target_eq` handles the real coercions and the square root. [OfficialCheck](checks/OfficialCheck.lean) uses a separate namespace and a parameter for the answer. There are eight definitional checks and four controls on the upstream text. [AlteredCheck](checks/AlteredCheck.lean) tests changes of domain, endpoint, squaring and quantifier. [The comparator](checks/comparator.json) checks the fresh challenge and solution exports. Its process sandbox is disabled on these local inputs. See [the audit notes](../REPRODUCIBILITY.md) before running code supplied by others.

## The analytic identification and its premises

Read [Window](Ruler170/Window.lean) and [Stationary](Ruler170/Stationary.lean) first. `Stationary.number` selects a real satisfying `Value` using classical choice. The definition refers only to the equations, support, mass and window. The theorem of existence and uniqueness is indispensable. For an evaluator independent of that choice see [SeriesAlgorithm](Ruler170/SeriesAlgorithm.lean) and [Expansion](Ruler170/Expansion.lean).

All short theorem names in the table have prefix `Erdos170.erdos170.` and are in [Attainment](Ruler170/Attainment.lean). The four kinds of input are identified below. The exact binder order and expanded definitions can be inspected in [Show.expected](checks/Show.expected), checked against the compiled environment.

| Theorem | Inputs | Conclusion |
|---|---|---|
| `equation_upper` | Tables | The reference bounds the answer from above |
| `hundred_upper` | Tables, Hundred | Upper endpoints for the limit and its square |
| `by_equations` | Tables, localization, blocks | Equality, the limit with this value and a unique real solving `Value` |
| `enclosures` | Tables, localization, blocks | The coarse enclosure |
| `hundred` | Tables, Hundred, localization, blocks | The two 100-place enclosures |
| `algorithm` | Narrow, localization, blocks | The specified finite evaluator has error less than `2^(-n)` |
| `series_by_equations` | Narrow, localization, blocks | A second signed series, absolute convergence and error less than `(1/2+2^(-32))·2^(-n)` |
| `regroup` | Narrow, localization, blocks | Both series agree on blocks of one or two terms. The earlier series evaluated by blocks gives the original limit |
| `read135` | Tables, localization, blocks | The fixed rational readout through 135, and the exact value of $u_{135}$ |
| `read327` | Tables, Hundred, localization, blocks | The finer rational readout through 327, and the exact value of $u_{327}$ |
| `frequent` | Narrow, localization, blocks | Correct individual numerators and digits with a uniform bound on omissions |
| `individuals` | Tables, Hundred, localization, blocks | The same guarantee for the two fixed rational trials to indices 129 and 321 |
| `analytic_value` | Narrow, Hundred, localization, blocks | Identification, enclosures, evaluator bound and all equality cases up to reflection |

1. [Tables](Ruler170/Tables.lean) gives tests on three fixed trial functions, including cell oscillations and matrix bounds. [Narrow](Ruler170/RationalInverse.lean) adds two short-strip bounds. They are checked externally by [reference.py](../checks/reference.py). The passage from them to a solution and to the error at every precision is formal. The rational bit-cost proof is in Section 11 and Appendix M.
2. [Hundred](Ruler170/Hundred.lean) uses a separate primal and transpose trial for the fine enclosure, checked by [precision.py](../checks/precision.py). Neither the general equality nor the new series takes this table as an input.
3. [Branches.Certificate](Ruler170/Branches.lean) requires one finite schedule and two implications for pairs of atomic measures with at most 1,062 points each. [Schedule](Ruler170/Schedule.lean) gives the admissible tests. Exact quadrature, the initial inequalities, the dual estimate, Bernstein subdivision and the lifting argument are formal. The specific multipliers, tree and coverage are checked outside Lean. See Appendices C, N and O.
4. [Borel.BlockTests](Ruler170/PointwiseBound.lean) requires a common grid and two functions, kernel choices at each variance and estimates for every admissible setting. [OperatorTests](Ruler170/OperatorTests.lean) and the gap and excess tests are parts of this premise. These are inequalities over whole ranges and measures. They require the analytic proofs and external certificates described in Appendices N, P and Q. In Lean they yield the three integrated estimates and the global conclusion.

No declaration computes all those inputs from the distributed numerical files in the kernel. A proof of an implication has all its hypotheses in its type. The presence of only three foundational axioms in the audit does not discharge those hypotheses.

## Source and replay

* The [source inventory](checks/sources.sha256) covers 197 files. The root and `Ruler170/` contain 166 modules. Five further Lean files in `checks/` are separate inputs for statement comparison, printed types and auditing. They do not form part of the proof.
* [recover.py](tools/recover.py) reads the [unaltered anonymous manuscript](upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf) with `pdfplumber`. All 50 printed files must match both their printed and [listed digests](upstream/listings.sha256). Of these, 25 are needed. Imports, visibility, some library names and tactics change for Lean 4.36.0. The replacements are in that script and [port-fixes.json](tools/port-fixes.json). The generated files must match [recovered.sha256](checks/recovered.sha256).
* The [module list](checks/modules.txt) includes all 191 proof modules, including those 25. The answer uses the integer grid, transfer and variational identity. The PDF's alternative polynomial formula, its standalone aggregate target and its Sage bounds are unnecessary here.
* [expected.tsv](checks/expected.tsv) lists 682 required declarations, including structures and definitions. [Audit.lean](checks/Audit.lean) walks types and values. The checks account separately for eleven implementation declarations generated by Lean and verify that none occurs in the logical closure. [audit.py](checks/audit.py) also checks dependencies of the definitions and theorems individually. In the declaration graph the integer answer, `Stationary.number`, `Stationary.Series.expansion` and `Regroup.sum` use 14, 17, 84 and 12 project declarations respectively, including themselves.
* The two main proofs of the limit and attainment use neither the polynomial trial nor the packed example. That example is used in the original bounds and in the unconditional prefix. The signatures of both analytic identifications are audited and their exported proofs and types are tested by mutation.

Use the [reproduction guide](../REPRODUCIBILITY.md) for a clean run and the [claims table](../CLAIMS.md) for the corresponding paper results. See [NOTICE.md](NOTICE.md) for source credits.
