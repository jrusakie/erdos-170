# Supplementary statement and kernel checks

The primary list has 170 entries, including the principal theorems, algorithm, definitions and bridge to the finite question. Some intermediate declarations used by the paper belong to separate proofs. This supplement keeps the primary list unchanged and adds a second export for those results.

## Coverage

The table concerns the current Lean sources throughout. An earlier name means that the same name and declaration class appeared in the previous list. A statement or proof can change while retaining its name.

| Role in the current inventory | Previous list | Further selections | Total |
|---|---:|---:|---:|
| Primary roots | 26 | 144 | 170 |
| Other selected declarations reached by the primary roots | 462 | 72 | 534 |
| Supplementary roots | 182 | 13 | 195 |
| Further inductive declarations reached by the supplementary roots | 12 | 0 | 12 |
| Total | 682 | 229 | 911 |

The 195 extra roots consist of 137 theorems and 58 definitions. The target inventory also includes the 12 inductive declarations which are dependencies of the additional roots. Every conclusion is interpreted with all the hypotheses in its type. For example, a kernel acceptance of a conditional theorem establishes the implication.

`primary.tsv` lists the original 170 targets. `previous.tsv` contains the 682 names used for comparison. `targets.tsv` is a table without a header. Its five tab-separated columns give the full Lean name, class, owning module, role and membership in the previous list. The four roles are `primary`, `core`, `additional` and `transitive`, in the order of the rows above. `signatures.tsv` adds the top-level binder shape, the number of universe parameters and SHA-256 commitments to the full type and, for definitions, the body. The expression encoding keeps the universe structure, de Bruijn indices, projections and literals. It omits binder names, binder presentation and expression metadata. A change to the meaning of an imported definition is also addressed by checking complete dependency graphs and the source and build manifests.

## Reproduction

Use Python 3.11 or later and the compiled project produced by the primary review. `$B` is its work directory, `$T` is the Lean 4.36.0 sysroot, `$N` is the Nanoda executable produced by `review/nanoda.py`, and `$S` is a separate empty directory. From the repository root run

```sh
python3 -IB review/supplement/check.py \
  --project "$B/project" --vendor "$B/vendor" \
  --work "$S" --toolchain "$T" --nanoda "$N"
python3 -IB review/supplement/receipt.py --work "$S"
```

The input profiles are macOS on Apple silicon and Linux on x86-64. The two profiles use different release binaries. They require the same project sources, project products and dependency files. The check compares all 2,744 sources, 13,720 project products and 45,585 dependency products against commitments before and after the kernel checks. It checks the release identities of `lean` and `leanexport` and reads the Nanoda build record. The enclosing build procedure controls the dependency sources, compiler installation and kernel build. An individual invocation on precompiled objects has a correspondingly smaller scope.

## What the checks do

1. `Capture.lean` reads the environment of `Ruler170.WeightLimit`. It records the 911 declarations, computes the two transitive closures and checks the owner and class of each declaration. Each closure contains exactly the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean kernel accepts a fresh copy of each additional theorem and must reject two copies with the type and the proof altered separately. The 137 positive and 274 negative controls are in the imported environment.
2. The inventories have 117,738 and 67,271 declarations, respectively, including imports. They share 65,380 declarations, giving 119,629 in the union. Seven altered inventory or signature checks exercise the treatment of missing declarations, new axioms, swapped definitions, weaker statements, changed binder status and incorrect module attribution.
3. `leanexport` produces one additional packet for the 195 roots. `packet.py` checks the declaration inventory, the safety flags and the axiom set and constructs a structural index. `Cross.lean` compares that index with the imported declarations, including proof terms, definitions, constructors, recursors, rules and universe levels. A second index with a single changed decimal digit of a natural literal must fail at the changed literal.
4. Nanoda checks a complete prefix ending at a project theorem. Replacing just its type by `False`, or just its proof by `True.intro`, must cause a type-checking failure in the test packet. Nanoda then checks the unmodified full export and prints the 195 roots and three axioms. The primary export is checked separately.
5. The reader checks the local logs and applies 16 mutations to copies of the report in memory. The command `python3 -IB review/supplement/receipt.py --receipt <report.json>` checks a compact record against the current supplement files. The theorem statements specify the mathematical hypotheses.

The independent kernel checks apply to declarations in the two transitive closures. A module can be compiled and replayed without contributing any declaration to the selected closures. The inventories therefore do not assert that every declaration in every module has been exported.

## Two arithmetic checks

```sh
python3 -IB review/supplement/witness.py --project lean \
  --fixed checks/candidates/fixed/refaudit/approx.json \
  --regenerated certificates/data/refaudit/approx.json
python3 -IB review/supplement/decimals.py --project lean --sections paper/sections
```

The first command compares the 980 effective polynomial coefficients and the four constant panels with the fixed rational Lean inputs. It computes the signed slope moments and the nominal masses with rational arithmetic and checks derivatives on separate pieces and the jumps at the joins. The regenerated slope is an adverse test for the fixed signed interval. The equalities between the exact solutions follow from uniqueness in the common window. The checks compare the trial data. Appendix A of the article proves the Newton estimates, including Lemma A.3.

The second command checks the implication from the formal error bound of 4.14 × 10⁻⁷⁵ to the 73-place decimal prefixes of the mass and its square. It rejects the stronger inference at 74 places, where the endpoint truncations differ. It checks the transcription and the final rational implication for the 100-place endpoints. The separate fine estimate is required for those endpoints.
