# Draft for a human contributor reviewing Erdős 170

Private working material. No submission has been made. The [site guide](https://erdosproblemaday.com/guide) calls for the contributor's own write-up and an account of what they personally verified. Codex prepared this text for that review. It does not record any personal check by a human or any authorization to distribute the work.

## Suggested title

Erdős 170. A signed series for the restricted sparse-ruler constant from the grid of v2dery and Eriksson's profile theorem

## Proposed scope

The proposed full solution combines the anonymous grid of v2dery and Eriksson's profile theorem with a finite counting inequality, explicit rational profiles and a signed series with a proved remainder. Please evaluate both the mathematical interpretation of “determine the value” and the proof.

## Statement for the contributor to assess

Let $F(N)$ be the minimum number of marks in $\{0,\dots,N\}$ realizing every distance $0,\dots,N$. For integers $t\ge2$ take $m=t^3$ and all nonnegative integer vectors $a$ of length $m$ and sum $t^4$. Define

$$
B_t=\max_a\ \min_{0\le d\le m-2t+1}\ \sum_{j=0}^{m-1-d}a_j a_{j+d},
\qquad H_t=\min\{3t,\lfloor\sqrt{\lfloor t^7/B_t\rfloor}\rfloor\}.
$$

With $u_n=\lfloor(H_{48\cdot 2^n}+24)/48\rfloor$ and $\delta_n=u_{n+1}-2u_n$ the answer is

$$
c=\lim_{N\to\infty}\frac{F(N)}{\sqrt N}=2+\sum_{j\ge0}\frac{\delta_j}{2^{j+1}},
\qquad \delta_j\in\{-1,0,1\}.
$$

The partial sum through $j=n-1$ is $u_n/2^n$ with error at most $5/(8\cdot2^n)$. The integer expression has no input from a ruler, the unknown limit, a numerical approximation or an oracle. Page 6 even eliminates the finite optimization by a bounded formula with products and integer divisions. The enumeration is too large to recommend as a numerical method.

## What changes relative to the earlier reviews

The anonymous [v2dery](https://erdosproblemaday.com/submission/v2dery) proposed an effective series for the reciprocal square. Its review left the decisive Lean dependency, a numerical certificate and a literature conflict unresolved. A separate local study, Ruler170, reconstructs the printed files and checks the original transfer. This shorter project keeps the integer grid and proves the value without importing the printed code. It gives a direct lower inequality for each finite ruler by counting overlapping windows. A maximizing array produces a strict rational profile with only a left endpoint atom. For $t\ge7$ its mass belongs to $[c,c+10/t)$. [Eriksson's reduction](https://airr.science/papers/ARR-2026-10K61V251K9NX9NG/versions/v1/), in the Lean version distributed with [Martini's work](https://erdosproblemaday.com/submission/9yx3u8), supplies rulers at arbitrarily large lengths. A prime-scale construction proves all-length convergence separately. The earlier verified partial result 9yx3u8 concerned an upper bound.

These arguments give $H_t-6\le tc<H_t+23/6$, from which the digits and error follow. The proof uses neither Sage nor a disputed decimal bound. Page 7 separately gives a finite rational profile implying $c^2<2.4421$. It also rules out the stated lower bound for free difference bases in [Yang and Liao, Theorem 1.3](https://doi.org/10.1360/SSM-2020-0323). The numerical example is an optional integer check in this short project. The longer study verifies the packed data and the free comparison in Lean and examines the original indexed text. Some typography in that text could not be fully resolved.

## Short verification route

1. Read [pages 1–6](paper/direct.pdf). Compare [the official file](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/170.lean), [Model](Short170/Model.lean) and [the proved goal](Short170.lean#L30). The [explicit theorem](Short170.lean#L65) also certifies the error. The closed answer term is distinct from the separate existence and bounds theorem.
2. Run `python3 -B checks/records.py`, then follow [README](README.md) to build `Short170` with Lean 4.36.0 and run the live checks. The pin for Google DeepMind is `5f2098d5aa4410777edbbc2d49b5b8671eec7835`. The solution uses 27 fully proved modules. Nine typed comparisons succeed and four changed questions fail. The recorded build used fresh solution sources and previously built dependency caches.
3. Examine the replay of 75,487 logical declarations in a fresh kernel environment and the complete exported inventory in Nanoda. Only `propext`, `Classical.choice` and `Quot.sound` appear as axioms. Missing roots, tainted proofs and substitutions of a theorem's type or proof are rejected. The compiler-generated execution helper excluded from the logical inventory is unreachable from all proof terms. [Evidence](EVIDENCE.md) identifies checks and limitations. The checkers share elaborated terms and the exporter needs separate scrutiny.

## Attribution and open review questions

A human requester selected the problem, provided the initial sources and specified the verification goals. OpenAI Codex (GPT-6) carried out this study's additional mathematical reasoning, verification, Lean development and drafting. Earlier contributions include the anonymous source, Eriksson, Martini, Iansen and [a concurrent finite-array approach](https://github.com/lefttosolve2/open-math-agents/pull/275340). See [source register](NOTICE.md). No priority claim is intended.

- Does the explicit series with an a priori error bound meet the intended standard for determining the value?
- Does the signed layer count account for both floor errors at the first and last admissible lag?
- Do the profile normalization and two tests per cell exactly match the version of the tower used?
- Does the prime interval theorem suffice after the seed is fixed, with no change in the quantifier over final lengths?
- Does the typeset original of Yang and Liao supply any extra premise in the transition from (4.3) to (4.4)?
- Which parts of the source-to-statement comparison and export should a human independently repeat?

The contributor still needs to decide on wording, personal verification, authorship, distribution rights, the exact version and its destination. The linked upstream sources contain previous work. No public address for this new draft has been created.
