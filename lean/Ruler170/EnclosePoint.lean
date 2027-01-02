module

public import Ruler170.EncloseTight

/-!
# Exact matching values and end slopes
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

def top := 1-b₀

theorem top_eq : edge (B-knot) = top := by norm_num [edge,top,B,knot,b₀]
theorem b_lo : 0 < b₀ := by norm_num [b₀]
theorem b_hi : 2*b₀ < top := by norm_num [b₀,top]
theorem b_pair : b₀ < 2*b₀ := by norm_num [b₀]
theorem b_mid : b₀ < top := b_pair.trans b_hi

theorem loc_mono : Monotone loc := by
  intro x y h
  exact div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left h (by positivity)) (le_refl _)) width_pos.le

theorem loc₀ : loc b₀ = -1 := by norm_num [loc,width,b₀,knot,B]
theorem loc₁ : loc top = 1 := by norm_num [loc,width,top,b₀,knot,B]
theorem loc₂ : loc (2*b₀) ∈ Icc (-0.52856:ℝ) (-0.528558) := by
  norm_num [loc,width,b₀,knot,B]

theorem loc_scale {x : ℝ} (e : x ∈ Icc b₀ top) :
    (Box.mk (-unit) unit).Holds ((unit:ℝ)*loc x) := by
  obtain ⟨l,r⟩ := e
  have a := loc_mono l
  have b := loc_mono r
  rw [loc₀] at a
  rw [loc₁] at b
  rw [Box.Holds,Int.cast_neg]
  constructor
  · simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left a unit_pos.le
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left b unit_pos.le

theorem one_eval (z : List ℤ) : eval z 1 = z.sum := by
  induction z with
  | nil => simp [eval]
  | cons a t ih => rw [eval,ih,List.sum_cons,Int.cast_add,one_mul]

theorem g_left : poly b₀ = 0 := by
  rw [poly,loc₀,atLeft_eval,curve_left,Int.cast_zero,zero_div]

theorem g_right : poly top = 1.59591266004424 := by
  rw [poly,loc₁,one_eval,curve_right]
  norm_num [M]

theorem p_right : P₁ top = 0 := by
  rw [P₁,value,loc₁,one_eval,finish,Int.cast_zero,zero_div]

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.p_right
