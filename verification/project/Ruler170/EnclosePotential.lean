module

public import Ruler170.EncloseCharge

/-!
# One potential accounts for every consecutive cell in a row
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

def U (h t x : ℝ) :=
  (1+t)*g x + (1+t)*inc G h (x+h) + t*inc G h (x+h+h)

theorem cost_eq (h t x : ℝ) :
    cost h t x = U h t x - U h t (x-h) + (loss h t + 0.000002) := by
  simp only [cost,U,fee,jump,inc,sub_add_cancel,add_sub_cancel_right]
  ring

variable {h t : ℝ}

theorem one_inc (p : 0 ≤ h) (x : ℝ) : 0 ≤ inc G h x ∧ inc G h x ≤ 4*h := by
  have E := support_lines G_reg S_mono (sub_le_self x p)
  unfold Trapped at E
  rw [sub_sub_cancel] at E
  exact ⟨le_trans (mul_nonneg (S_range _).1 p) E.1,
    le_trans E.2 (mul_le_mul_of_nonneg_right (S_range _).2 p)⟩

theorem affine_inc (p : 0 ≤ h) {x : ℝ} (a : 2*b₀ ≤ x) :
    inc G h (x+h) = terminal*h := by
  have e := le_add_of_nonneg_right (a:=x) p
  have E := support_lines G_reg S_mono e
  unfold Trapped at E
  rw [S_late a,S_late (a.trans e),add_sub_cancel_left] at E
  rw [inc,add_sub_cancel_right]
  exact le_antisymm E.2 E.1

theorem variation (p : 0 ≤ h) (s : 0 ≤ t) (x y : ℝ) :
    U h t y - U h t x ≤ (1+t)*1.596 + (1+2*t)*4*h := by
  have u : 0 ≤ 1+t := by positivity
  have L : 0 ≤ U h t x := add_nonneg
    (add_nonneg (mul_nonneg u (g_range _).1) (mul_nonneg u (one_inc p _).1))
    (mul_nonneg s (one_inc p _).1)
  have A := mul_le_mul_of_nonneg_left (g_range y).2 u
  have B := mul_le_mul_of_nonneg_left (one_inc p (y+h)).2 u
  have C := mul_le_mul_of_nonneg_left (one_inc p (y+h+h)).2 s
  apply le_trans (sub_le_self _ L)
  unfold U
  linarith only [A,B,C]

theorem variation_late (p : 0 ≤ h) (s : 0 ≤ t) {x y : ℝ} (a : 2*b₀ ≤ x) (b : 2*b₀ ≤ y) :
    U h t y - U h t x ≤ (1+t)*(1.596-0.5344) := by
  unfold U
  rw [affine_inc p a,affine_inc p b,affine_inc p (a.trans (le_add_of_nonneg_right p)),
    affine_inc p (b.trans (le_add_of_nonneg_right p))]
  have L := sub_le_sub (g_range y).2 (g_floor x a)
  linarith only [mul_le_mul_of_nonneg_left L (show 0 ≤ 1+t by positivity)]

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.variation_late
