# An exact characterization of the restricted sparse-ruler constant

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Reproduction](../README.md#reproduction) · [Sources](formalization.yaml)

## The finite problem

Fix $N\in\mathbb N$. A ruler is a set $A\subseteq\lbrace 0,\ldots,N\rbrace$ such that every integer $k$ from $0$ through $N$ occurs as $y-x$ for two marks. Write $F(N)$ for the minimum of $|A|$. The full set of sites is admissible, so the minimum exists. For instance, the marks $0,1,4,6$ realise distances $1,2,3,4,5,6$. Three marks give at most three positive differences, hence $F(6)=4$.

This is the restricted minimum in the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/170.lean). Two conventions matter. Lean's natural-number subtraction truncates at zero. For $k>0$ the condition $k=y-x$ forces $y>x$, and for $k=0$ one may take $x=y$. Thus the zero-distance condition means that $A$ is nonempty. It is automatic for $N>0$ and gives $F(0)=1$. Lean assigns a value to division by zero at $N=0$, which cannot affect a limit at infinity. For $N>0$ the largest required distance forces both endpoints to be marks.

## The limit

`RestrictedRuler170.integralLimit` states that exactly one quadruple $(a,b,h,w)$ satisfies the conditions below and that

$$
\lim_{N\to\infty}\frac{F(N)}{\sqrt N}=a+\int_b^1 h(t)\thinspace dt .
$$

Write $m$ for the right side. The equations defining it do not refer to rulers, a limit or an optimisation problem.

* The parameters satisfy $|a-0.6266|\le 0.017$ and $0.160103\le b\le 0.160297$.
* Both real-valued functions vanish outside $[b,1]$. On this interval $h$ is continuous, $h(b)=0$, and $w$ is bounded and Borel measurable. Extension by zero preserves Borel measurability. Continuity of $h$ across the right endpoint is not required.
* Throughout $[0,1]$ one has $|h(t)-f_0(t)|\le 0.017$. With $u=3t-3/2$, the function $f_0$ is $1.11+0.928u-0.352u^2-0.149u^3+0.05u^4+0.009u^5$ on $[0.1602,0.8398]$. To the left it is zero, to the right it is $1.5959$. All terminating decimals in the specification denote exact rationals in the reals.
* The first two equations hold pointwise on $[b,1]$, the first for $t$ and the second for $x$. All integrals use Lebesgue measure.

$$
\begin{aligned}
a h(t)+\int_{\mathbb R} h(x)h(x+t)\thinspace dx &=1,\\
a w(x)+\int_{\mathbb R} w(t)\bigl(h(x-t)+h(x+t)\bigr)\thinspace dt &=1,\\
\int_{\mathbb R} w(t)h(t)\thinspace dt &=1 .
\end{aligned}
$$

The zero extensions reduce the first integral to $[b,1-t]$ when this interval is nonempty and to zero otherwise. The last two integrals can be restricted to $[b,1]$. The [preprint](https://github.com/jrusakie/erdos-170/blob/ae918fd8d76eb8d2d259cc7ae877a1bd965d7af1/paper/constant.pdf) specifies a triple admitting a bounded Borel adjoint $w$ and also states that $w$ is unique. The formal assertion includes this pointwise uniqueness. Uniqueness refers to this explicit neighbourhood. The equations could have other solutions elsewhere.

## The minimum and the equality cases

`RestrictedRuler170.minimumAndEquality` applies to **any** solution of those conditions. Existence follows from the first theorem. This second theorem gives $a>0$, $0<b<1/2$, $h\ge 0$, and integrability of $h$, $w$ and all three integrands, for every real shift where relevant. In particular, the convention for a non-integrable function in Lean cannot supply any of these integrals. The conversions `Real.toNNReal` and `ENNReal.ofReal` in `profile` discard no negative mass.

A finite positive Borel measure $\mu$ on the real line is feasible if it gives no mass to the complement of $[0,1]$ and

$$
\mu * ((x\mapsto -x)_{\sharp}\mu)\ \ge\ \lambda|_{[-1,1]} .
$$

The symbol $\lambda$ denotes Lebesgue measure, and the inequality holds on **every Borel set**. Atoms and singular measures are allowed. Every feasible $\mu$ has $\mu([0,1])\ge m$. Equality holds precisely for the two distinct measures

$$
\mu_* = a\delta_0+h(x)\thinspace dx,\qquad (x\mapsto 1-x)_{\sharp}\mu_* .
$$

The reflection $x\mapsto 1-x$ fixes the midpoint of the interval. It differs from the negation in the autocorrelation. Reflecting both coordinates changes their difference to its negative, which leaves the difference distribution unchanged by exchange of coordinates. The first measure has an atom of mass $a>0$ at zero and no atom at one. Its reflection therefore gives zero mass to $\lbrace 0\rbrace$. The set equality in Lean includes attainment and feasibility in both orientations. The neighbourhood used to select the solution does not constrain the competing measures. There is a single value of the limit, a single solution of the equations in this window and a pair of minimising measures. Neither statement asserts uniqueness of the marks of a finite ruler or addresses the problem with unrestricted support.

## Where the proofs enter

The private lemma `specification` in [Solution](Solution.lean) establishes equivalence with the internal system by unpacking and rebuilding its fields in both directions. The ruler definition and feasible class match by definitional equality. The internal answer is eliminated in favour of the displayed integral.

| Step | Location |
|---|---|
| Restricted rulers and the passage to feasible masses | [Limit](Ruler170/Limit.lean), [AllSpans](AllSpans.lean), [Variational](Variational.lean) |
| Sign and integrability for the solution of the equations | [Window](Ruler170/Window.lean), [Correlation](Ruler170/Correlation.lean), [Pairing](Ruler170/Pairing.lean) |
| Selection of the solution and the identity for its mass | [FocusSelection](Ruler170/FocusSelection.lean), `integral_value` |
| Lower bound for every competitor and a feasible point attaining it | [FocusMinimum](Ruler170/FocusMinimum.lean), `restricted_lower` and `restricted_profile` |
| Exhaustion and distinctness of the two orientations | [FocusEquality](Ruler170/FocusEquality.lean), `minimizers` and [FocusAlternate](Ruler170/FocusAlternate.lean), `distinct_profiles` |
| Identification of the discrete limit | [FocusDetermination](Ruler170/FocusDetermination.lean), `integral_limit` |

The all-span transfer and the variational description connect the discrete problem with the measure minimum. The construction of the selected solution uses checked residual bounds. For the lower bound a putative strict improvement gives a marked competitor, to which the finite cover in [FocusCover](Ruler170/FocusCover.lean) applies. Rigidity is proved at equality, without assuming that the competing measure has a density. The finite certificates enter through Lean proofs. Neither a numerical table from the article nor the success of an external solver is a hypothesis of the two selected declarations.

## Relation to previous work

The limit is of interest in additive combinatorics because requiring each individual distance constrains the distribution of marks, even when the span is large. The equality statement also addresses a question about measures. It classifies all extremisers of the continuous problem under its support constraint.

* [Erdős and Gál](https://users.renyi.hu/~p_erdos/1948-09.pdf) studied convergence. [Niedzielski's formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000001) establishes convergence between the classical bounds. Here the open value slot is replaced by a specified integral.
* The [anonymous transfer paper](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/versions/v1/) supplies the transfer and grid arguments used here. [Eriksson](https://doi.org/10.5281/zenodo.24731489) gives a related continuous reduction. [Martini](https://github.com/rolottr/erdos-170-sparse-rulers/tree/46529002aa9eb167ed71b7ffe0e2e73f70f68da8) used packed arithmetic for upper bounds. The [source notes](NOTICE.md) detail these dependencies.
* [Chen and Gu](https://arxiv.org/abs/2610.18888v1) considered the continuous comparison and a trial measure with an atom and a gap. [SeanSagait](https://github.com/SeanSagait/c1c-autocorrelation-certificate/tree/308005a40a6df640b4f2124ef7d812522b792f42) studied the first integral equation up to normalisation. A bound for an unrestricted autocorrelation problem alone cannot establish the restricted minimum. [Castro Puertas](https://hexagonmath.org/2612.03517v2) gives two-sided bounds for the squared limit.
* The [finite-array work of jgabel27 and Codex](https://github.com/lefttosolve2/open-math-agents/blob/b53502fada92950b4d4c569b907864366d2627b4/proofs/Erdos170.erdos170.lean) and [our earlier expansion](https://github.com/jrusakie/erdos-170/tree/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac) give different formulae using finite searches. The latter was expensive even at low precision. The equations here specify the value without requiring that search. Neither compared declaration makes a claim about cost.

The [preprint's comparison](https://github.com/jrusakie/erdos-170/blob/5e0c358f2ff787d89f186ec41a3fd37c548b55df/PRIOR-WORK.md) gives further references. The comparison here concerns the two claims above. The numerical precision, figures and cost estimates in the article lie outside its scope.

## Scope of verification

[Comparator](comparator.json) selects exactly the two stated theorems. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The two `sorry` terms in [Challenge](Challenge.lean) mark the statements to compare. Both proofs are in [Solution](Solution.lean), which imports Mathlib and `Ruler170.FocusDetermination`, independently of `Challenge`.

The [development manifest](DEVELOPMENT.sha256) records the 2,749 underlying Lean modules. Of these, 2,725 are byte for byte those of the [published development](https://github.com/jrusakie/erdos-170/tree/cb5380f5fffb9a82ebd4c1f68c9656136ef9ea35/verification/project), nineteen are changed and five are new. Sixteen of these twenty-four concern the evaluation of two finite certificates. [FocusQuick](Ruler170/FocusQuick.lean) checks the localization certificate directly on natural numbers. The theorem `link_spec` in [FocusQuickSound](Ruler170/FocusQuickSound.lean) proves that every block accepted in this way is accepted by the check `Move.link` of the published development, whose data are now kept packed. [GramOctetCheck](Ruler170/GramOctetCheck.lean) reads the eight rows of a block by shifts and masks and proves that the test is the same, and [GramNumeral](Ruler170/GramNumeral.lean) assembles the largest numerals from shorter ones. The other eight prove a step for an arbitrary function or option, or through a product of integers, before applying it to the certified data: [LanesApproximation](Ruler170/LanesApproximation.lean), [LanesTests](Ruler170/LanesTests.lean), [EncloseOscillation](Ruler170/EncloseOscillation.lean), [EncloseDigits](Ruler170/EncloseDigits.lean), [JetFreeze](Ruler170/JetFreeze.lean), [GapLevels](Ruler170/GapLevels.lean), [ExactFast](Ruler170/ExactFast.lean) and [ExactOutput](Ruler170/ExactOutput.lean). Their results are unchanged, and a checker with a small stack or limited memory can now read them. The 594 data files of the localization certificate are unchanged.

The two selected statements are those of the published edition. In both comparison files the auxiliary proof `all_sites` is now an explicit term, because Comparator also compares the proofs on which a statement depends. The transitive module imports of `Solution` reach 2,732 modules. Four supplementary `Focus` modules and thirteen `Weight` modules lie outside this import closure. A build of [WeightLimit](Ruler170/WeightLimit.lean) covers the full development. Module counts measure imports, not the proof dependencies used by an individual declaration.

Juan Rusakiewicz Serna directed the research, set its objectives and verification priorities, and takes responsibility for its publication. Anthropic Claude contributed to the analytic construction, numerical checks, recovery tools and original manuscript, and wrote the direct evaluation of the certificates with its proofs. OpenAI Codex contributed further arguments, the other Lean proofs and the comparison interface. The [metadata](formalization.yaml) records their respective roles. The author's contribution to this Lean project is distributed under [Apache 2.0](../LICENSE), with [third-party notices](NOTICE.md).
