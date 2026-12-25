# Erdős #170 · A signed binary series for the restricted sparse-ruler constant

**Review edition R1 · Juan Rusakiewicz (@jrusakie)**  
[Manuscript](manuscript/rulers.pdf) · [Completed question](preview/FormalConjectures/ErdosProblems/170.lean) · [Explicit theorem](Ruler170/Beginning.lean#L128) · [Reproduction](REPRODUCE.md) · [Attribution and AI use](PROVENANCE.md)

For marks confined to the integers from 0 through N, write F(N) for the minimum number that realize every distance. The proposed value of the limit F(N)/√N is

$$2+\sum_{j=0}^\infty \frac{\delta_j}{2^{j+1}},\qquad \delta_j\in\{-1,0,1\}.$$

[The finite rule](Ruler170/Arithmetic.lean) uses integer arithmetic on weak compositions. Page 1 gives the formula. Its error after n digits is at most 5/(8·2ⁿ). The computation is prohibitively large, even for small n. No enumeration of sparse rulers is used to specify the value.

This is a reconstruction of [anonymous submission v2dery](https://erdosproblemaday.com/submission/v2dery) with a direct effective answer and additional formal results. Credit for the transfer, full convergence argument, grid bounds and original series belongs to the anonymous author. No claim of priority or external verdict is made.

## Referee route

1. Read pp. 1–4. Compare [the exact question](upstream/170.lean.txt) with its [completed counterpart](preview/FormalConjectures/ErdosProblems/170.lean). The latter is a viewer copy of the exact source the native generator produced. The original holes only occur in the separate upstream comparison.
2. Check the theorem `Erdos170.erdos170.explicit` and the [exported types](results/436-types.txt). Underscores in this display omit proof bodies. The mathematical files contain the proofs. [Audit roots and axioms](results/436-roots-axioms.tsv) identify the checked declarations.
3. For the argument over all lengths see pp. 4–6. For both directions of transfer see pp. 6–11. The projection and carry arguments deserve particular scrutiny. Pages 11–12 distinguish the earlier series for the reciprocal square from the requested value.
4. For the conflict with Yang and Liao, read pp. 13–14 and run `python3 -B checks/direct.py`. This small integer calculation and its [Lean refinement proof](Ruler170/Refine.lean) give a separate upper bound. [The unrestricted comparison](Ruler170/Comparison.lean) needs no hypothesis about convergence for the free problem. The earlier Sage enclosure is not part of this claim.
5. [Rebuild the proof](REPRODUCE.md). The optional extra results [attainment](native/Attainment.lean) and [a modulus for the original sequence](native/Rate.lean) are included in 4.36. The proof of the value needs neither.

## Local verification record

| Edition | Modules | Named roots | Transitive declarations | Evidence |
|---|---:|---:|---:|---|
| Lean 4.24.0, original sources plus additions | 55 | 143 | 50,826 | [Build](results/424-build.log) · [Replay and Nanoda](results/424-audit.log) |
| Lean 4.36.0, native Formal Conjectures solution | 48 | 171 | 57,285 | [Build](results/436-build.log) · [Comparison](results/436-compare.log) · [Replay and Nanoda](results/436-audit.log) |

Each edition passed a local clean build, empty-environment kernel replay and an independent checker implementation. Both runs used the same host. The only postulates found were `propext`, `Classical.choice` and `Quot.sound`. The two editions share a mathematical argument. Neither constitutes an independent human review.

[Source and distribution checksums](SHA256SUMS) · [Small certificate output](results/witness.log) · [Original question](https://www.erdosproblems.com/170)
