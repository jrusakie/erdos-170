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
-- Changes: the definitions below are repeated in the namespace `Rebuilt`, with the
-- answer as a parameter, and compared with the original compiled module.
import FormalConjectures.ErdosProblems.«170»

/-!
The original question, compiled with its three `sorry`, against the text used here.
checks/compare.py checks that the definitions in `Rebuilt` are, character by
character, those of upstream/170.lean.txt and of Ruler170/Limit.lean.
This file is compiled in a scratch directory and never enters the package.
-/
namespace Rebuilt
open scoped Topology

namespace Erdos170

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
lemma trivial_ruler_is_perfect (N : ℕ) : TrivialRuler N ∈ PerfectRulersLengthN N := by
    simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset, Finset.range_subset]
    exact ⟨by simp, fun k hk => ⟨0, by simp, k, hk, rfl⟩⟩

/-- We define a function `F N` as the minimum cardinality of an `N`-perfect ruler of length `N`. -/
def F (N : ℕ) : ℕ :=
    Finset.min' (Finset.image Finset.card (PerfectRulersLengthN N))
                (Finset.image_nonempty.mpr ⟨TrivialRuler N, trivial_ruler_is_perfect N⟩)

/-- The upstream question with its answer slot made a parameter. -/
def Target (x : ℝ) : Prop :=
  Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x)

end Erdos170

namespace Erdos170
noncomputable abbrev lower_bound := √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0})
noncomputable abbrev upper_bound := √3
def Existing : Prop :=
  ∃ x ∈ Set.Icc lower_bound upper_bound,
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x)
end Erdos170
end Rebuilt

open Lean Meta Elab Term

/-- Abstract the actual answer constant from the actual elaborated type.
The result is a function of x without the upstream placeholder. -/
elab "fcSlot%" : term => do
  let info ← getConstInfo `Erdos170.erdos170
  let answer ← getConstInfo `Erdos170.erdos170.answer
  unless (info.type.find? (fun e => e.isConstOf answer.name)).isSome do
    throwError "expected the answer constant in the question"
  withLocalDeclD `x answer.type fun x => do
    let body := info.type.replace fun e => if e.isConstOf answer.name then some x else none
    mkLambdaFVars #[x] body

namespace UpstreamCheck

theorem coverage :
    Rebuilt.Erdos170.PerfectRuler = Erdos170.PerfectRuler := rfl
theorem domains :
    Rebuilt.Erdos170.PerfectRulersLengthN = Erdos170.PerfectRulersLengthN := rfl
theorem trivial :
    Rebuilt.Erdos170.TrivialRuler = Erdos170.TrivialRuler := rfl
theorem minimum :
    Rebuilt.Erdos170.F = Erdos170.F := rfl
theorem target :
    Rebuilt.Erdos170.Target = fcSlot% := rfl

theorem lower :
    Rebuilt.Erdos170.lower_bound = Erdos170.lower_bound := rfl
theorem upper :
    Rebuilt.Erdos170.upper_bound = Erdos170.upper_bound := rfl
theorem existing :
    Rebuilt.Erdos170.Existing = type_of% Erdos170.erdos170.existing_bounds := rfl

-- This control deliberately retains the hole of the original file.
theorem external_control :
    Rebuilt.Erdos170.Target Erdos170.erdos170.answer = type_of% Erdos170.erdos170 := rfl

#print target
#print axioms coverage
#print axioms domains
#print axioms trivial
#print axioms minimum
#print axioms target
#print axioms lower
#print axioms upper
#print axioms existing
#print axioms external_control
#print axioms Erdos170.erdos170.answer
#print axioms Erdos170.erdos170
#print axioms Erdos170.erdos170.existing_bounds
end UpstreamCheck
