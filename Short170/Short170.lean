/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adaptation. The official definitions through F are in Short170.Model.
-- The two original target types and the bound abbreviations are retained here.
module

public import Short170.Arithmetic

@[expose] public section
open scoped Topology
namespace Erdos170

noncomputable def erdos170.answer : ℝ := Ruler170.value

/-- The problem is to determine the limit of the sequence $\frac{F(N)}{\sqrt{N}}$ as $N \to \infty$. -/
@[category research open, question value, AMS 5]
lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by
  rw [erdos170.answer, Ruler170.value_eq]
  exact Short170.convergence

/-- A known lower bound to the limit by Leech [Le56], which is $1.56\dots$. -/
noncomputable abbrev lower_bound := √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0})
/-- A known upper bound obtained by constructing Wichmann's Rulers [Wi63]. -/
noncomputable abbrev upper_bound := √3

/-- The existence of the limit has been proved by Erdős and Gál [ErGa48].
The lower bound has been proven by Leech [Le56], who refined an argument of Rédei and Rényi.
The upper bound is due to Wichmann [Wi63]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000001"]
lemma erdos170.existing_bounds :
  ∃ x ∈ Set.Icc lower_bound upper_bound,
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) := by
  refine ⟨Short170.C, ⟨?_, Short170.upper⟩, Short170.convergence⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨Short170.nonnegative,csSup_le ⟨_,1,by norm_num,rfl⟩ ?_⟩
  rintro y ⟨t,ht,rfl⟩
  exact Ruler170.Leech.cost t ht

theorem erdos170.effective (n : ℕ) :
    |(Ruler170.numerator n : ℝ)/2^n - erdos170.answer| < 1 / 2^n :=
  Ruler170.effective n

theorem erdos170.rationals : IsGLB Short170.offers erdos170.answer := by
  rw [erdos170.answer,Ruler170.value_eq]
  exact Short170.rational_infimum

open Ruler170.Arithmetic

/-- All conclusions in a single statement. The coefficients in this formulation
use only finite sums, products and ordinary integer arithmetic. -/
theorem erdos170.explicit :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop
      (𝓝 ((2:ℝ) + ∑' i : ℕ, (delta i:ℝ)/2^(i+1))) ∧
    (∀ i, -1 ≤ delta i ∧ delta i ≤ 1) ∧
    Summable (fun i : ℕ => |(delta i:ℝ)/2^(i+1)|) ∧
    (∀ n : ℕ, |(2:ℝ) + ∑ i ∈ Finset.range n, (delta i:ℝ)/2^(i+1) -
      erdos170.answer| ≤ (5/8)/2^n) := by
  have h₀ : (u 0:ℝ) = 2 := by rw [u_eq,Ruler170.start]; norm_num
  refine ⟨?_,?_,?_,?_⟩
  · have hv := formula
    rw [h₀] at hv
    rw [← hv]
    exact erdos170
  · intro i
    rw [delta_eq]
    exact Ruler170.digit_range i
  · simp only [delta_eq]
    exact Ruler170.absolute
  · intro n
    have hc := certified n
    rw [h₀] at hc
    exact hc

end Erdos170

#print axioms Erdos170.erdos170.answer
#print axioms Erdos170.erdos170
#print axioms Erdos170.erdos170.existing_bounds
#print axioms Erdos170.erdos170.effective
#print axioms Erdos170.erdos170.explicit
#print axioms Erdos170.erdos170.rationals
