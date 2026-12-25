# Erdős #170 · The restricted sparse-ruler constant

**Juan Rusakiewicz Serna** · *Independent Researcher, Spain* · [ORCID 0009-0005-3830-8689](https://orcid.org/0009-0005-3830-8689)

[![Short170 verification](https://github.com/jrusakie/erdos-170/actions/workflows/verify.yml/badge.svg?branch=review-r2)](https://github.com/jrusakie/erdos-170/actions/workflows/verify.yml?query=branch%3Areview-r2)

**R2 · Proposed solution for review** · [Eight-page paper](Short170/paper/direct.pdf) · [Lean theorem](Short170/Short170.lean#L65) · [Reproduce](Short170/README.md) · [Español](Short170/GUIA.md)

Let $F(N)$ be the minimum number of marks in $\{0,\dots,N\}$ covering every distance from 0 to $N$. The proposed answer is

$$
\lim_{N\to\infty}\frac{F(N)}{\sqrt N}=c=2+\sum_{j=0}^{\infty}\frac{\delta_j}{2^{j+1}},
\qquad \delta_j\in\{-1,0,1\}.
$$

The [integer algorithm](Short170/Short170/Algorithm.lean) determines the first $n$ terms' partial sum with error at most $5/(8\cdot 2^n)$. It does not evaluate ruler minima. The computation is prohibitively large. The value is an effective series, with no numerical enclosure assumed.

## What changed since [R1](https://github.com/jrusakie/erdos-170/releases/tag/certificate-v1.0.0)

**Start with [Short170](Short170).** The new proof uses the anonymous grid from [v2dery](https://erdosproblemaday.com/submission/v2dery), a direct count of overlapping windows, strict rational profiles, and Eriksson's general transfer theorem in the version distributed by [Martini](https://erdosproblemaday.com/submission/9yx3u8). It requires neither the anonymous Lean listings nor PDF extraction. The full transfer proof is included. Section 2 establishes convergence for all lengths before the argument uses arbitrarily large spans.

1. Compare the [original question](Short170/reference/170.lean.txt), [model](Short170/Short170/Model.lean) and [answer](Short170/Short170.lean#L30). The [explicit theorem](Short170/Short170.lean#L65) gives the digits, convergence and remainder.
2. Follow [the build and audit instructions](Short170/README.md) or inspect the [Linux workflow](.github/workflows/verify.yml). It fetches pinned dependencies, uses Mathlib's public cache, builds the solution, compares the statement, replays the kernel and runs Nanoda with negative controls. Check the actual run for its result.
3. [Ruler170](Ruler170/README.md) is a supplementary study. Its [long paper](Ruler170/manuscript/rulers.pdf) reconstructs v2dery, examines the conflicting published bound and develops alternative arguments. The [dual result](Ruler170/DUAL.md) is separate. CI verifies the stored records for this package only. The [replay instructions](Ruler170/REPRODUCE.md) describe the full local audits.

Short170 includes an updated author block and contact address. The proof files are unchanged. Both packages retain dated preparation notes and working drafts. Statements about unpublished materials in those snapshots describe the time of preparation. [R1](R1/README.md) is archived unchanged and the original tag remains available.

## Credit and limits

Juan Rusakiewicz Serna (@jrusakie) chose the question and sources and requested adversarial checks. OpenAI Codex (GPT-6) developed the additional arguments and formalization, performed the checks and drafted the materials. See [Short170 credits](Short170/NOTICE.md), [Ruler170 provenance](Ruler170/PROVENANCE.md) and [notices](Ruler170/NOTICE.md) for prior authors, related work and licenses. No claim of priority, independent human verification or tracker acceptance is made.
