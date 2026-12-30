module

public import Bridge
public import Transfer

@[expose] public section

/-! # The minimum in the pinned restricted-ruler question -/

namespace SparseRulers.Reference

open Finset

private theorem full_ruler (N : ℕ) : IsRuler N (range (N+1)) := by
  refine ⟨fun a ha ↦ Nat.le_of_lt_succ (mem_range.mp ha), fun d _ hd ↦ ?_⟩
  exact ⟨0, by simp, by simpa using Nat.lt_succ_of_le hd⟩

theorem rulers_nonempty (N : ℕ) : (rulers N).Nonempty :=
  ⟨range (N+1), (mem_rulers_iff ..).mpr ⟨full_ruler N, ⟨0, by simp⟩⟩⟩

/-- The minimum cardinality of the admissible sets, including the upstream convention at zero. -/
noncomputable def F (N : ℕ) : ℕ :=
  ((rulers N).image Finset.card).min' ((rulers_nonempty N).image _)

theorem minimizer (N : ℕ) : ∃ A : Finset ℕ, IsRuler N A ∧ A.card = F N := by
  obtain ⟨A, hA, hc⟩ := mem_image.mp (min'_mem _ ((rulers_nonempty N).image Finset.card))
  exact ⟨A, ((mem_rulers_iff ..).mp hA).1, hc⟩

theorem F_le_card {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (hA : IsRuler N A) : F N ≤ A.card :=
  min'_le _ _ (mem_image.mpr ⟨A, (mem_rulers_pos hN A).mpr hA, rfl⟩)

/-- A positive distance has a witness in the set of ordered pairs. -/
theorem span_le_card_sq {N : ℕ} {A : Finset ℕ} (hA : IsRuler N A) : N ≤ A.card^2 := by
  let diffs := (A ×ˢ A).image fun p ↦ p.2 - p.1
  have hs : Icc 1 N ⊆ diffs := by
    intro d hd
    obtain ⟨x,hx,hy⟩ := hA.2 d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    exact mem_image.mpr ⟨(x,x+d), mem_product.mpr ⟨hx,hy⟩, by simp⟩
  simpa [diffs, sq] using (card_le_card hs).trans (card_image_le (f := fun p : ℕ × ℕ ↦ p.2-p.1))

theorem span_le_F_sq (N : ℕ) : N ≤ (F N)^2 := by
  obtain ⟨A,hA,he⟩ := minimizer N
  simpa [← he] using span_le_card_sq hA

theorem feasible_cost (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hμ : Feasible μ) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ N > L, (F N : ℝ)^2 ≤ ((μ.real (Set.Icc 0 1))^2+ε)*N := by
  obtain ⟨N,hN,A,hA,ha⟩ := feasible_to_rulers μ hμ hε L
  have hc : (F N : ℝ) ≤ A.card := by exact_mod_cast F_le_card (Nat.zero_lt_of_lt hN) hA
  exact ⟨N,hN,(pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2).trans ha⟩

end SparseRulers.Reference

#print axioms SparseRulers.Reference.feasible_cost
