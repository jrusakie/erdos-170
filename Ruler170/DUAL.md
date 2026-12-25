# How long can a ruler with a fixed number of marks be?

**Supplement to the manuscript on Erdős 170.** The original review of [v2dery](https://erdosproblemaday.com/submission/v2dery) noted a consequence for Wichmann's conjecture. This separate check identifies the dual constant exactly, translates both notions of optimality and proves the consequence for the [precise Google statement](upstream/SparseRuler.lean.txt). No proof of the answer in the main manuscript uses this supplement.

## 1. The maximum length

Fix a positive mark budget $k$ and put
$$
L(k)=\max\{N\ge0:F(N)\le k\}.
$$
The set contains zero because $F(0)=1$. It is bounded by $k^2$ since every distance needs a pair. It contains $k-1$ by the completely marked ruler. Its maximum obeys
$$
F(L(k))=k.
$$
Indeed, adjoining the point $N+1$ to a ruler for $N$ leaves the old differences intact and realizes the one new distance using zero. Therefore $F(N+1)\le F(N)+1$. A spare mark at the furthest span would contradict maximality. This argument makes no monotonicity assumption on $F$. See [step and saturation](dual/Capacity.lean#L183).

As $L(k)\to\infty$, the squared form of the answer in [the main paper](manuscript/rulers.pdf#page=1) gives

$$
\frac{k^2}{L(k)}=\frac{F(L(k))^2}{L(k)}
    \longrightarrow c^2,\qquad
\boxed{\displaystyle \lim_{k\to\infty}\frac{L(k)}{k^2}=
\left(2+\sum_{j\ge0}\frac{\delta_j}{2^{j+1}}\right)^{-2}}.
$$

Here $c^2\ge 2$ by counting both orientations of each positive difference. The division is harmless for $k\ge2$. The [formal dual limit](dual/Capacity.lean#L231) is obtained from the full limit along this subsequence followed by inversion. This also explains the units of the anonymous author's earlier polynomial series for $1/c^2$. No numerical certificate occurs in this implication.

## 2. Marks and segments

Google uses lists $g$ of natural numbers. The span is the sum $N$ of the entries. The $m=1+\mathrm{length}(g)$ prefix sums, including the empty sum, form a set $A(g)$. Entries may be zero, so the safe inequality is $|A(g)|\le m$. Every prefix sum belongs to $[0,N]$. The predicate `IsComplete` is precisely membership of $A(g)$ in the finite family used for the minimum in Erdős 170. The two quantifier orders for the pair of witnesses agree on interchanging their names. Both predicates use natural subtraction, also for the difference zero.

Conversely every admissible finite set contains $0,N$. If $N=0$, the list is empty. Otherwise remove the largest mark $N$, encode the remaining set ending at $M<N$, and append $N-M$. This induction gives exactly one prefix position per mark, as proved in [encode](dual/Capacity.lean#L121). Applying it to a minimizer yields a complete list with $F(N)$ positions. For complete $g$ it follows that

- `IsMinimal g` holds exactly when $m=F(N)$.
- `IsMaximal g` holds exactly when $N=L(m)$. For the forward direction compare with an encoded minimizer at $L(m)$. By saturation it also has $m$ positions. For the reverse direction every list with $m$ positions has at most $m$ marks.
- Hence `IsMaximal g` implies `IsMinimal g`, and `IsOptimal g` is equivalent to `IsMaximal g`. Every positive budget actually admits an optimal list with that many distinct marks. Their spans are unbounded.

These equivalences use both the finite maximum and saturation. Simply replacing “at most” by “exactly” or postulating positive gaps would skip part of the proof. See [the cardinality bounds](dual/Capacity.lean#L163), [equivalences](dual/Capacity.lean#L242) and [realization](dual/Capacity.lean#L263).

## 3. What fails for the Wichmann family

For either orientation of the standard list $W(r,s)$,
$$
m=4r+s+3,\qquad N=4r(r+s+2)+3(s+1),\qquad
m^2+m-2-3N=(2r-s+1)^2\ge0.
$$
For all sufficiently large $N$, the [separate rational upper witness](manuscript/rulers.pdf#page=17) and convergence give $F(N)^2<2.4421 N$. If such a list is minimal then $m=F(N)$. For $N\ge10$ the estimate $m^2<2.5N$ gives $m<N/2$. Consequently $m^2+m<3N$, which contradicts the identity. Thus **every sufficiently long Wichmann list and its reversal fail even minimality**. There are optimal lists of arbitrarily large length by Section 2, so the eventual statement in the reference is false. This last nonvacuity step is essential. The theorem concerns the displayed family, without any assertion about every conceivable extension of it.

The identity and obstruction were already given on [page 22 of the anonymous manuscript](upstream/ARR-2026-3Y19VD63TP8SHBP5-v1.pdf#page=22). A [separate Lean refutation](https://github.com/lefttosolve2/open-math-agents/pull/142221) credited to @NOELOO6 with Codex cites Lluis Eriksson and [vidvudsc's capacity argument](https://github.com/lefttosolve2/open-math-agents/pull/138267). We read that PR's description and verified its merge metadata. No code from either PR is imported here. This supplement uses the answer to 170 to determine the exact maximum-span limit and checks the stronger eventual exclusion directly. It makes no priority claim.

## 4. Checking this supplement

The [unchanged reference file](upstream/SparseRuler.lean.txt) comes from [Google DeepMind](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Wikipedia/SparseRuler.lean). Its Git blob `e5f9d35a5b75ac2d3012569d9c6b6cc918a9fdc8` also matched the default branch when checked on 25 December 2026 UTC. The [verified source](dual/Capacity.lean) copies the definitions and the two arithmetic lemmas verbatim. It names the exact proposition `SparseRuler.WichmannStatement` and proves its negation. The reference's open theorem is never loaded. An exact source comparison in [the driver](verify_dual.py) rejects four mutations of the definitions, quantifiers or conclusion. This is a byte comparison. The semantic checks are the Lean proofs of [complete_iff](dual/Capacity.lean#L95), [optimal_iff](dual/Capacity.lean#L256), [eventual_exclusion](dual/Capacity.lean#L292) and [not_wichmann_conjecture](dual/Capacity.lean#L306).

Use the last command in Section 3 of [REPRODUCE.md](REPRODUCE.md) after the native build. Check the [compilation](evidence/dual/build.log), [printed proposition](evidence/dual/Capacity.log), [audit](evidence/dual/audit.log), [per-root axioms](evidence/dual/roots-axioms.tsv) and [Nanoda output](evidence/dual/independent/main.pp). This branch shares the 48-module native proof and adds [32 required names](dual/roots.tsv). Its inventory overlaps the other checks.
