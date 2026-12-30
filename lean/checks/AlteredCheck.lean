import OfficialCheck
/-! Four altered versions of the question. This file must fail at all four. -/
open scoped Topology
open Erdos170

-- Every equality below must fail at its own rfl.
theorem domain_mutation :
    (fun N => (Finset.range (N+2)).powerset.filter (PerfectRuler N))
      = PerfectRulersLengthN := rfl

theorem edge_mutation :
    (fun N (A : Finset ℕ) => ∀ k ∈ Finset.range N, ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀)
      = PerfectRuler := rfl

theorem squared_mutation :
    (fun x : ℝ => Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 (x^2)))
      = Rebuilt.Erdos170.Target := rfl

theorem subsequence_mutation :
    (fun x : ℝ => Filter.Tendsto (fun N : ℕ => F (2*N) / √(2*N:ℕ)) Filter.atTop (𝓝 x))
      = Rebuilt.Erdos170.Target := by
  unfold Rebuilt.Erdos170.Target
  with_reducible rfl
