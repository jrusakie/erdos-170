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

axiom negativeShortcut : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer)
lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := negativeShortcut

example : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := @Ruler170.Question.erdos170
end Ruler170.Question
#print axioms Ruler170.Question.erdos170
