module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Tactic

@[expose] public section

/-! # Common row, edge fibers and rank loss in the projection argument -/

namespace SparseRulers.Projection

open Finset Matrix

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]

/-- When two vertices have disjoint lines away from their common row, their product
spaces intersect only in that row. Private padding can be included as extra rows. -/
theorem shared_row {ι : Type*} [DecidableEq ι] (d : ι) (A B : ι → Subspace K W)
    (hd : ∀ i ≠ d, Disjoint (A i) (B i)) :
    Submodule.pi Set.univ A ⊓ Submodule.pi Set.univ B =
      (A d ⊓ B d).map (LinearMap.single K (fun _ : ι ↦ W) d) := by
  ext f
  constructor
  · rintro ⟨ha, hb⟩
    have hA i := Submodule.mem_pi.mp ha i (Set.mem_univ i)
    have hB i := Submodule.mem_pi.mp hb i (Set.mem_univ i)
    refine ⟨f d, ⟨hA d, hB d⟩, ?_⟩
    funext i
    by_cases hi : i = d
    · subst i
      simp
    · have hz : f i ∈ (⊥ : Subspace K W) :=
        (disjoint_iff_inf_le.mp (hd i hi)) (show f i ∈ A i ⊓ B i from ⟨hA i, hB i⟩)
      have hz' : f i = 0 := by simpa using hz
      simp [LinearMap.single_apply, Pi.single_eq_of_ne hi, hz']
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    constructor <;> apply Submodule.mem_pi.mpr <;> intro i _
    · by_cases hi : i = d <;> simp_all [LinearMap.single_apply, Pi.single_eq_of_ne]
    · by_cases hi : i = d <;> simp_all [LinearMap.single_apply, Pi.single_eq_of_ne]

/-- Injectivity is required only on the sum at the selected edge. -/
theorem edge_fibers (T : W →ₗ[K] V) (U U' : Subspace K W)
    (h : Set.InjOn T ↑(U ⊔ U')) :
    (U.map T).dualAnnihilator ⊔ (U'.map T).dualAnnihilator = ((U ⊓ U').map T).dualAnnihilator := by
  rw [← Subspace.dualAnnihilator_inf_eq]
  congr 1
  apply le_antisymm _ (Submodule.map_inf_le T)
  rintro v ⟨⟨x, hx, rfl⟩, y, hy, he⟩
  have hyx : y = x := h ((le_sup_right : U' ≤ U ⊔ U') hy) ((le_sup_left : U ≤ U ⊔ U') hx) he
  exact ⟨x, ⟨hx, hyx ▸ hy⟩, rfl⟩

private theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hm := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hf a).2)
    have hp := mul_nonneg (hf a).1 (Finset.sum_nonneg (s := s) fun i _ ↦ (hf i).1)
    linarith only [hm, hp]

/-- The probability that a uniform square matrix is singular is at most
the reciprocal of the field size minus one, uniformly in the dimension. -/
theorem singular_fraction_le (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    let q : ℝ := Fintype.card K
    1 - (Nat.card (GL (Fin n) K) : ℝ) / (q ^ n) ^ n ≤ 1 / (q - 1) := by
  classical
  let q : ℝ := Fintype.card K
  change 1 - _ / (q ^ n) ^ n ≤ 1 / (q - 1)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have hq0 : 0 < q := by linarith
  have hpow (i : Fin n) : q ^ (i : ℕ) ≤ q ^ n :=
    pow_le_pow_right₀ hq.le i.isLt.le
  have count : (Nat.card (GL (Fin n) K) : ℝ) = ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
    rw [Matrix.card_GL_field, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := Nat.pow_le_pow_right (Fintype.card_pos (α := K)) i.isLt.le
    simp [Nat.cast_sub hi, q]
  have ratio : (Nat.card (GL (Fin n) K) : ℝ) / (q ^ n) ^ n =
      ∏ i : Fin n, (1 - q ^ (i : ℕ) / q ^ n) := by
    rw [count]
    have step (i : Fin n) : 1 - q ^ (i : ℕ) / q ^ n = (q ^ n - q ^ (i : ℕ)) / q ^ n := by
      rw [sub_div, div_self (pow_ne_zero _ hq0.ne')]
    simp_rw [step, Finset.prod_div_distrib]
    simp
  have union_bound := one_sub_sum_le_prod Finset.univ (fun i : Fin n ↦ q ^ (i : ℕ) / q ^ n)
    (fun i ↦ ⟨by positivity, (div_le_one (pow_pos hq0 _)).mpr (hpow i)⟩)
  have geom := geom_sum_mul q n
  have bound : (∑ i : Fin n, q ^ (i : ℕ) / q ^ n) ≤ 1 / (q - 1) := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range]
    apply (div_le_div_iff₀ (pow_pos hq0 _) (sub_pos.mpr hq)).mpr
    linarith only [geom]
  rw [ratio]
  linarith only [union_bound, bound]

end SparseRulers.Projection

#print axioms SparseRulers.Projection.shared_row
#print axioms SparseRulers.Projection.edge_fibers
#print axioms SparseRulers.Projection.singular_fraction_le
