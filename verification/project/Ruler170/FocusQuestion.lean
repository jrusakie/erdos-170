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
-- Changes: fresh namespace, solved value slot, explicit bridges, and proof.
module

public import Ruler170.FocusDetermination
public import Ruler170.FocusOneEquation

/-!
The upstream question is repeated in a fresh namespace to allow a
definition of the answer directly by the independent rational series.
The archived file with its open slots is never imported.
-/

@[expose] public section
open scoped Topology

namespace Ruler170.Question

/-- An $N$-perfect ruler is a finite subset $A \subseteq \mathbb{N}$ (the marks), such that each
positive integer $k \leq N$ can be measured, that is, expressed as a difference $k = a_1 - a_0$
with $a_0, a_1 \in A$. The set $A$ is then also called a difference basis w.r.t. $N$. -/
@[reducible]
def PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀

/-- We define the set of all $N$-perfect rulers $A$ of length $N$, i.e.
subsets $A \subseteq \{0, \dots, N\}$, s.t. $A$ is $N$-perfect.
This is also called a restricted difference basis w.r.t. $N$. -/
def PerfectRulersLengthN (N : ℕ) :
    Finset (Finset ℕ) := (Finset.range (N + 1)).powerset.filter (PerfectRuler N)

/-- The trivial ruler with all marks $\{0, \dots, N\}$. -/
abbrev TrivialRuler (N : ℕ) : Finset ℕ := Finset.range (N+1)

/-- Sanity Check: the trivial ruler is actually a perfect ruler if $K \geq N$ -/
@[category API, AMS 5]
lemma trivial_ruler_is_perfect (N : ℕ) : TrivialRuler N ∈ PerfectRulersLengthN N := by
    simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset, Finset.range_subset]
    exact ⟨by simp, fun k hk => ⟨0, by simp, k, hk, rfl⟩⟩

/-- We define a function `F N` as the minimum cardinality of an `N`-perfect ruler of length `N`. -/
def F (N : ℕ) : ℕ :=
    Finset.min' (Finset.image Finset.card (PerfectRulersLengthN N))
                (Finset.image_nonempty.mpr ⟨TrivialRuler N, trivial_ruler_is_perfect N⟩)

noncomputable def erdos170.answer : ℝ := Ruler170.Exact.Short.answer

theorem coverage_eq : PerfectRuler = Erdos170.PerfectRuler := rfl
theorem domains_eq : PerfectRulersLengthN = Erdos170.PerfectRulersLengthN := rfl
theorem minimum_eq : F = Erdos170.F := rfl

theorem at_zero : F 0 = 1 := Erdos170.at_zero

/-- The problem is to determine the limit of the sequence $\frac{F(N)}{\sqrt{N}}$ as $N \to \infty$. -/
@[category research open, question value, AMS 5]
lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by
  rw [minimum_eq]
  exact Erdos170.erdos170.restricted_limit

theorem value_slot (x : ℝ) :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) ↔ Stationary.Value x := by
  rw [minimum_eq]
  exact Erdos170.erdos170.restricted_iff x

theorem rational_slot (x : ℝ) :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) ↔
      ∀ n, |(Rapid.Construct.calculate n:ℝ) - x| < (1/2:ℝ)^n := by
  rw [minimum_eq]
  exact Erdos170.erdos170.effective_limit x

theorem contact_slot (x : ℝ) :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) ↔ IsLeast Contact.costs x := by
  rw [minimum_eq]
  exact Contact.characterization x

theorem series_slot (x : ℝ) :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) ↔
      HasSum (fun i ↦ (Exact.Short.term i:ℝ)) (x-2) := by
  have hs := Exact.Short.expansion_certificate.2.1
  constructor
  · intro h
    rw [tendsto_nhds_unique h erdos170]
    exact hs
  intro h
  have e : x = Exact.Short.answer := by linarith only [h.unique hs]
  rw [e]
  exact erdos170

open Rapid.Construct

/-- Every precision has a finite witness. Conversely, even witnesses chosen
independently at each precision force the same value of the limit. -/
theorem witness_slot (x : ℝ) :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) ↔
      ∀ n : ℕ, ∃ l : List ℤ, ∃ y : ℚ, guarded n l = some y ∧
        |(y:ℝ) - x| < (1/2:ℝ)^n := by
  constructor
  · intro h n
    rw [tendsto_nhds_unique h erdos170]
    exact ⟨padded n,approximation n,guarded_complete n,guarded_sound (guarded_complete n)⟩
  intro h
  suffices x = Exact.Short.answer by rw [this]; exact erdos170
  by_contra e
  have p := abs_pos.mpr (sub_ne_zero.mpr e)
  obtain ⟨n,d⟩ := exists_pow_lt_of_lt_one (half_pos p) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨l,y,q,r⟩ := h n
  rw [abs_sub_comm] at r
  linarith only [d,r,guarded_sound q,abs_sub_le x (y:ℝ) Exact.Short.answer]

end Ruler170.Question

#print Ruler170.Question.erdos170.answer
#check @Ruler170.Question.erdos170
#check @Ruler170.Question.value_slot
#check @Ruler170.Question.rational_slot
#check @Ruler170.Question.contact_slot
#check @Ruler170.Question.series_slot
#check @Ruler170.Question.witness_slot
#print axioms Ruler170.Question.F
#print axioms Ruler170.Question.coverage_eq
#print axioms Ruler170.Question.domains_eq
#print axioms Ruler170.Question.minimum_eq
#print axioms Ruler170.Question.at_zero
#print axioms Ruler170.Question.erdos170.answer
#print axioms Ruler170.Question.erdos170
#print axioms Ruler170.Question.value_slot
#print axioms Ruler170.Question.rational_slot
#print axioms Ruler170.Question.contact_slot
#print axioms Ruler170.Question.series_slot
#print axioms Ruler170.Question.witness_slot
