module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! # Complete restricted sparse rulers -/

namespace SparseRulers

/-- All marks lie in the prescribed interval and witness every positive distance up to its end. -/
def IsRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧ (∀ d, 0 < d → d ≤ N → ∃ a ∈ A, a + d ∈ A)

/-- Arbitrarily long restricted rulers with a common upper bound on squared mark density. -/
def HasSquaredCost (c : ℚ) : Prop :=
  ∀ L : ℕ, ∃ N, L < N ∧ ∃ A : Finset ℕ, IsRuler N A ∧ (A.card : ℚ) ^ 2 ≤ c * N

end SparseRulers
