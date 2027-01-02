# The restricted sparse-ruler constant

[Juan Rusakiewicz Serna](https://orcid.org/0009-0005-3830-8689) · Erdős problem 170 · Lean 4.36.0

A ruler of span $N$ has integer marks in $\lbrace 0,\ldots,N\rbrace$ and measures every integer distance from $0$ to $N$. Let $F(N)$ be the minimum number of marks. This formalization determines the limit of $F(N)/\sqrt N$ exactly, through three integral equations with one solution in an explicit window. It also describes all the measures attaining the corresponding minimum.

[Mathematical account](lean/README.md) · [Statement](lean/Challenge.lean) · [Proof](lean/Solution.lean) · [Comparator](lean/comparator.json) · [Metadata](lean/formalization.yaml)

The two selected declarations are `RestrictedRuler170.integralLimit` and `RestrictedRuler170.minimumAndEquality`. The [statement file](lean/Challenge.lean) imports Mathlib alone and leaves their proofs open for comparison. The [solution file](lean/Solution.lean) supplies the proofs.

## Reproduction

Use a fresh checkout of the exact source commit with Git, Elan and a SHA-256 utility. The Lake manifest pins Mathlib and its dependencies. Check the source files before building.

```sh
shasum -a 256 -c SHA256SUMS
cd lean
lake exe cache get
lake build Ruler170.WeightLimit Challenge Solution
```

On Linux, `sha256sum -c SHA256SUMS` also works. The cache command retrieves dependency artifacts. Building `Ruler170.WeightLimit` includes the supplementary modules as well as the sources used by `Solution`. Warnings for the two deliberate placeholders belong to `Challenge`. To inspect the proof dependencies separately, run the following in `lean/` after the build.

```sh
printf '%s\n' 'import Solution' '/-! Inspect dependencies. -/' \
  '#print axioms RestrictedRuler170.integralLimit' \
  '#print axioms RestrictedRuler170.minimumAndEquality' | lake env lean --stdin
```

On an Apple M5 Pro the build takes 11,400 CPU-seconds, and the largest process uses 4.3 GiB. Exporting `Solution` takes 7 minutes, and a build on Linux (arm64) gives the same export byte for byte. Three kernels accept the exported proofs: Lean's, with one thread, in 50 minutes, con-ron, with two workers, in 20, and NanoDa, with four threads, in 11.

## Sources and terms

The [preprint](https://github.com/jrusakie/erdos-170/blob/ae918fd8d76eb8d2d259cc7ae877a1bd965d7af1/paper/constant.pdf) describes the equations and the analytic argument. The [claim and evidence matrix](https://github.com/jrusakie/erdos-170/blob/ae918fd8d76eb8d2d259cc7ae877a1bd965d7af1/CLAIMS.md) links statements to Lean declarations, and [a further file](https://github.com/jrusakie/erdos-170/blob/ae918fd8d76eb8d2d259cc7ae877a1bd965d7af1/review/Article.lean) proves 16 results of the article in its own notation from the modules of that edition. The [verification notes](lean/README.md#scope-of-verification) state how the modules of this branch differ from them. The [development manifest](lean/DEVELOPMENT.sha256) identifies the 2,749 underlying modules independently of the two comparison files.

The author's contribution to this Lean project is distributed under [Apache 2.0](LICENSE). [Third-party notices](NOTICE) and [source details](lean/NOTICE.md) identify material with its own terms. The article and its separate numerical package are outside this source snapshot.
