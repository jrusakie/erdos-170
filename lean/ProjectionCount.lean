module

public import Projection
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

/-! # Uniform projection estimates over all linear maps -/

namespace SparseRulers.Projection

open Finset Module
open scoped Classical LinearAlgebra.Projectivization BigOperators

variable {K W V : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] [Fintype V] [Fintype (W →ₗ[K] V)]

/-- Each nonzero vector has uniform image, including zero, for the uniform law on all maps. -/
theorem mean_killed {w : W} (hw : w ≠ 0) :
    (𝔼 T : W →ₗ[K] V, if T w = 0 then (1 : ℝ) else 0) = 1 / Fintype.card V := by
  let e : (W →ₗ[K] V) →ₗ[K] V := LinearMap.applyₗ w
  have he : Function.Surjective e := fun y ↦ by
    obtain ⟨g, _, hg⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule K W) →ₗ[K] V) (show w ∉ (⊥ : Submodule K W) by simpa using hw) y
    exact ⟨g, hg⟩
  have hd := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he, finrank_top] at hd
  have cnt : Fintype.card V * Fintype.card ↥(LinearMap.ker e) = Fintype.card (W →ₗ[K] V) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := V),
      Module.card_eq_pow_finrank (K := K) (V := ↥(LinearMap.ker e)), ← pow_add, hd,
      Module.card_eq_pow_finrank (K := K) (V := W →ₗ[K] V)]
  have byFiber : (univ.filter (fun T : W →ₗ[K] V ↦ T w = 0)).card =
      Fintype.card ↥(LinearMap.ker e) :=
    (Fintype.card_subtype (fun T : W →ₗ[K] V ↦ T w = 0)).symm
  rw [Fintype.expect_eq_sum_div_card, sum_boole, byFiber, ← cnt, Nat.cast_mul]
  field_simp

/-- Counting projective directions bounds singularity independently of correlations between
the images of different edges. -/
theorem mean_irregular (U : Subspace K W) [Fintype U] (hcard : Fintype.card U = Fintype.card V) :
    (𝔼 T : W →ₗ[K] V, if Set.InjOn T (U : Set W) then (0 : ℝ) else 1) ≤
      1 / (Fintype.card K - 1) := by
  letI : Fintype (ℙ K U) := Fintype.ofFinite _
  let hit (T : W →ₗ[K] V) (p : ℙ K U) : ℝ := if T (p.rep : W) = 0 then 1 else 0
  have hh (T : W →ₗ[K] V) :
      (if Set.InjOn T (U : Set W) then (0 : ℝ) else 1) ≤ ∑ p, hit T p := by
    by_cases h : Set.InjOn T (U : Set W)
    · simp only [h, if_true]
      exact sum_nonneg fun _ _ ↦ by dsimp [hit]; split <;> norm_num
    simp only [h, if_false]
    unfold Set.InjOn at h
    push_neg at h
    obtain ⟨x, hx, y, hy, heq, hne⟩ := h
    let v : U := ⟨x-y, U.sub_mem hx hy⟩
    have hv : v ≠ 0 := fun hh ↦ hne (sub_eq_zero.mp (congrArg Subtype.val hh))
    let p := Projectivization.mk K v hv
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
    have hp : T (p.rep : W) = 0 := by
      change T ((Projectivization.mk K v hv).rep : W) = 0
      rw [← ha]
      change T ((a : K) • (x-y)) = 0
      rw [map_smul, map_sub, heq, sub_self, smul_zero]
    have hhit : hit T p = 1 := if_pos hp
    rw [← hhit]
    exact single_le_sum (fun i _ ↦ by dsimp [hit]; split <;> norm_num) (mem_univ p)
  have hmean (p : ℙ K U) : (𝔼 T, hit T p) = 1 / Fintype.card V :=
    mean_killed (fun he ↦ p.rep_nonzero (Subtype.ext he))
  have h := expect_le_expect (s := univ) (fun T _ ↦ hh T)
  rw [expect_sum_comm] at h
  simp only [hmean, sum_const, card_univ, nsmul_eq_mul] at h
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hp := Projectivization.card' K U
  simp only [Nat.card_eq_fintype_card, hcard] at hp
  have hc : (Fintype.card V : ℝ) = Fintype.card (ℙ K U) * ((Fintype.card K : ℝ)-1) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℝ) hp
  apply h.trans
  have hq' : (1 : ℝ) < Fintype.card K := by exact_mod_cast hq
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (sub_pos.mpr hq')]
  linarith

end SparseRulers.Projection
