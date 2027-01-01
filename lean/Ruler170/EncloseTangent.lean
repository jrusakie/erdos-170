module

public import Ruler170.EncloseRegular

/-!
# Convexity through all joining points
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem S_range (x : ℝ) : 0 ≤ S x ∧ S x ≤ 4 := by
  rcases lt_or_ge x b₀ with h|h
  · rw [S,ite_eq_left h]
    norm_num
  rcases le_total x (2*b₀) with a|a
  · rw [S_mid ⟨h,a⟩]
    constructor <;> linarith only [h,a,show b₀ < 0.162 by norm_num [b₀]]
  rw [S_late a]
  norm_num [terminal,b₀]

theorem S_mono : Monotone S := by
  intro x y e
  rcases lt_or_ge x b₀ with h|h
  · rw [S,ite_eq_left h]
    exact (S_range y).1
  rw [S,S,ite_eq_right h.not_gt,ite_eq_right (h.trans e).not_gt]
  gcongr

theorem upper_slope : Monotone majorD := by
  refine increasing ?_
  intro x y e a
  unfold majorD
  rcases a.1 with h|h
  · rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    have q := e.trans_le h
    rw [S,v,ite_eq_left q,ite_eq_left q]
    rcases h.eq_or_lt with rfl|h
    · rw [S_mid ⟨le_rfl,b_pair.le⟩,v_mid ⟨le_rfl,b_mid.le⟩]
      linarith only [first_slope.2]
    simp [S,v,h]
  rcases a.2.2 with m|m
  · rw [v_mid ⟨h,e.trans m⟩,v_mid ⟨h.trans e,m⟩]
    rcases a.2.1 with p|p
    · rw [S_mid ⟨h,e.trans p⟩,S_mid ⟨h.trans e,p⟩]
      obtain ⟨t,tv,hv⟩ := increments P₁_D e
      have r := (second t ⟨h.trans tv.1,tv.2.trans m⟩).2
      linarith only [hv,mul_le_mul_of_nonneg_right r (sub_nonneg.mpr e)]
    rw [S_late p,S_late (p.trans e)]
    exact sub_le_sub_left (falling ⟨p,e.trans m⟩ ⟨p.trans e,m⟩ e) _
  rw [v_late m,v_late (m.trans e)]
  exact sub_le_sub (S_mono e) le_rfl

theorem lower_slope : Monotone minorD := by
  refine increasing ?_
  intro x y e a
  unfold minorD
  rcases a.1 with h|h
  · rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    have q := e.trans_le h
    rw [v,ite_eq_left q]
    rcases h.eq_or_lt with rfl|h
    · rw [v_mid ⟨le_rfl,b_mid.le⟩]
      linarith only [e,first_slope.1]
    rw [v,ite_eq_left h]
    linarith only [e]
  rcases a.2.2 with m|m
  · rw [v_mid ⟨h,e.trans m⟩,v_mid ⟨h.trans e,m⟩]
    obtain ⟨t,tv,hv⟩ := increments P₁_D e
    have r := (second t ⟨h.trans tv.1,tv.2.trans m⟩).1
    linarith only [hv,mul_le_mul_of_nonneg_right r (sub_nonneg.mpr e)]
  rw [v_late m,v_late (m.trans e)]
  linarith only [e]

end Ruler170.Enclose
#print axioms Ruler170.Enclose.upper_slope
