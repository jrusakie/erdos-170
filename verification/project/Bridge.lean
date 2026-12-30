module

public import SparseRulers.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

/-! # Comparison with the pinned Formal Conjectures statement -/

namespace SparseRulers.Reference

/-- The coverage predicate in the reference includes the zero distance. -/
def PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀

/-- The powerset in the reference enforces the interval restriction. -/
noncomputable def rulers (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range (N + 1)).powerset.filter (PerfectRuler N)

/-- An extra nonemptiness condition reconciles the definitions at every span. -/
theorem mem_rulers_iff (N : ℕ) (A : Finset ℕ) :
    A ∈ rulers N ↔ IsRuler N A ∧ A.Nonempty := by
  classical
  rw [rulers, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hcov⟩
    obtain ⟨b, hb, _⟩ := hcov 0 (by simp)
    refine ⟨⟨fun a ha ↦ Nat.le_of_lt_succ (Finset.mem_range.mp (hsub ha)), ?_⟩, b, hb⟩
    intro d hd hN
    obtain ⟨x, hx, y, hy, he⟩ := hcov d (Finset.mem_range.mpr (by omega))
    exact ⟨x, hx, (show x + d = y by omega) ▸ hy⟩
  · rintro ⟨⟨hspan, hcov⟩, b, hb⟩
    refine ⟨fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hspan x hx)), ?_⟩
    intro k hk
    obtain rfl | hpos := Nat.eq_zero_or_pos k
    · exact ⟨b, hb, b, hb, by omega⟩
    · obtain ⟨x, hx, hy⟩ := hcov k hpos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      exact ⟨x, hx, x + k, hy, by omega⟩

/-- The admissible finite sets agree for every positive span. -/
theorem mem_rulers_pos {N : ℕ} (hN : 0 < N) (A : Finset ℕ) :
    A ∈ rulers N ↔ IsRuler N A := by
  rw [mem_rulers_iff]
  refine and_iff_left_of_imp fun h ↦ ?_
  obtain ⟨x, hx, _⟩ := h.2 N hN le_rfl
  exact ⟨x, hx⟩

/-- The reference admits exactly the singleton at span zero. -/
theorem mem_rulers_zero (A : Finset ℕ) : A ∈ rulers 0 ↔ A = {0} := by
  rw [mem_rulers_iff]
  constructor
  · rintro ⟨h, a, ha⟩
    have hz : a = 0 := Nat.eq_zero_of_le_zero (h.1 a ha)
    ext b
    simp only [Finset.mem_singleton]
    exact ⟨fun hb ↦ Nat.eq_zero_of_le_zero (h.1 b hb), fun hb ↦ (hb.trans hz.symm) ▸ ha⟩
  · rintro rfl
    simp [IsRuler]

end SparseRulers.Reference

#print axioms SparseRulers.Reference.mem_rulers_iff
#print axioms SparseRulers.Reference.mem_rulers_pos
#print axioms SparseRulers.Reference.mem_rulers_zero
