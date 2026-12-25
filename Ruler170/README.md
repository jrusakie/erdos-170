# An exact series for Erdős problem 170

**Local review candidate · 25 December 2026**

For marks in $\{0,\ldots,N\}$ covering every distance, the limit of the minimum number of marks divided by $\sqrt N$ is

$$
c=2+\sum_{j\ge0}\frac{\delta_j}{2^{j+1}},\qquad \delta_j\in\{-1,0,1\}.
$$

[Page 1 of the manuscript](manuscript/rulers.pdf#page=1) gives a finite integer expression for every digit. The first $n$ digits determine $c$ with absolute error at most $5/(8\cdot 2^n)$. This is an exact computable value. Obtaining digits by that formula is impractical. The numerical interval in Appendix A has a separate proof.

The fundamental transfer theorem and the earlier exact series are the anonymous author's work in [submission v2dery](https://erdosproblemaday.com/submission/v2dery) and the [AIRR deposit](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/). This reconstruction supplies a direct signed series, the formal identification, a second proof and a check of the conflicting published bound. It makes no claim to priority, peer review or a new verdict from the tracker.

## Read the result

- [Manuscript](manuscript/rulers.pdf) and [LaTeX source](manuscript/rulers.tex). Page 2 maps the two proofs.
- [Official specification](upstream/170.lean.txt) and [completed module](evidence/436/170.lean.txt). The latter is a byte-for-byte copy of the source built in Lean 4.36. Its imports are generated locally.
- [Signed formula in Lean](Ruler170/Beginning.lean#L128), [finite arithmetic](Ruler170/Arithmetic.lean), [second proof](profiles/DirectFormula.lean) and [all-length profiles](profiles/Classification.lean).
- [Maximum span and Wichmann's conjecture](DUAL.md). This separate check identifies the dual limit $1/c^2$ in the official gap-list model.
- [Reproduction and trust boundaries](REPRODUCE.md), [evidence matrix](EVIDENCIAS.md), [declaration locations](evidence/locations.tsv), [provenance](PROVENANCE.md) and [notices](NOTICE.md).
- [Guía en castellano](GUIA.md) and [English review draft](SUBMISSION-DRAFT.md). Human authorship and authorization for any submission are outstanding.

## Check the result

From the unpacked `Ruler170` directory, with Python 3.12, first inspect the stored evidence.

```sh
python3 -B verify_receipts.py
```

This offline command checks all release hashes, named roots, closure counts, axiom reports, control failures, the generated official comparison and the printed Nanoda headers. It verifies the records only. For a proof check, rebuild from the published inputs and run the two checkers as in [REPRODUCE.md](REPRODUCE.md). The optional `--sources` check regenerates or compares 55, 48, 48 and 1 source files in the four builds and compares them against the build receipts.

| Checked together | Local modules | Named roots | Declarations replayed by Lean and checked by Nanoda |
|---|---:|---:|---:|
| [4.24.0](evidence/424/audit.log) | 55 | 143 | 50,826 |
| [4.36.0](evidence/436/audit.log) | 48 | 171 | 57,285 |
| [4.36.0 with the extension](evidence/profiles/audit.log) | 96 | 351 | 59,036 |
| [4.36.0 with the separate dual check](evidence/dual/audit.log) | 49 | 203 | 57,367 |

The inventories overlap. A retained [list of postulates per root](evidence/profiles/roots-axioms.tsv) accompanies each run. The only postulates found in the complete closures were `propext`, `Classical.choice` and `Quot.sound`. A separate [reference comparison](evidence/436/compare.log) deliberately detects the three placeholders in the original specification. Those placeholders are absent from the certified builds.

The submitted question has a single limit as its answer. Three useful places to inspect are `Erdos170.erdos170` for the official target, `Erdos170.erdos170.explicit` for the digits and error, and `Erdos170.direct_formula` for the alternative derivation. The exact solution uses no external interval code. `Ruler170.Unrestricted.exclusion` addresses the conflicting lower bound for free difference bases without claiming their exact limit.

## Status

The human requester supplied the problem and archived sources. OpenAI Codex (GPT-6) prepared this reconstruction, its additional proofs, code, tests and drafts. No human review of this version is asserted. The [site's guide](https://erdosproblemaday.com/guide) calls for the contributor's own write-up and disclosure of who did each part. Nothing has been submitted or published by this study.
