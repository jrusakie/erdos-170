module

public import Ruler170.EncloseTangent

/-!
# Three chord inequalities and the local charge for positive curvature
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

def inc (f : ℝ → ℝ) (h x : ℝ) := f x - f (x-h)
def jump (h x : ℝ) := inc G h (x+h) - inc G h x
def fee (h t x : ℝ) := (1+t)*jump h x + t*jump h (x+h)
def loss (h t : ℝ) := 4.6*(1+t)*t*h^2

variable {h t : ℝ}

theorem advance {f d : ℝ → ℝ} (a : Regular f d) (m : Monotone d)
    (p : 0 ≤ h) (s : 0 ≤ t) (x : ℝ) :
    t*inc f h x ≤ f (x+t*h) - f x := by
  have e := (support_lines a m (show x-h ≤ x by linarith)).2
  have c := (support_lines a m (show x ≤ x+t*h by linarith [mul_nonneg s p])).1
  unfold inc
  linarith only [mul_le_mul_of_nonneg_left e s,c]

theorem retreat {f d : ℝ → ℝ} (a : Regular f d) (m : Monotone d)
    (p : 0 ≤ h) (s : 0 ≤ t) (x : ℝ) :
    f x - f (x-(1+t)*h) ≤ (1+t)*inc f h x := by
  have q : x-(1+t)*h ≤ x-h := by linarith only [mul_nonneg s p]
  have e := (support_lines a m q).2
  have c := (support_lines a m (show x-h ≤ x by linarith)).1
  unfold inc
  linarith only [e,mul_le_mul_of_nonneg_left c s]

theorem stretch_G (p : 0 ≤ h) (s : 0 ≤ t) (t₁ : t ≤ 1) (x : ℝ) :
    G (x+(1+t)*h) - G x ≤ (1+t)*inc G h x + fee h t x := by
  have e : x+h ≤ x+(1+t)*h := by linarith only [mul_nonneg s p]
  have q : x+(1+t)*h ≤ x+h+h := by linarith only [mul_le_mul_of_nonneg_right t₁ p]
  have b := (support_lines G_reg S_mono e).2
  have c := (support_lines G_reg S_mono q).1
  simp only [fee,jump,inc,add_sub_cancel_right]
  linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr t₁),mul_le_mul_of_nonneg_left c s]

theorem jump_nonneg (p : 0 ≤ h) (x : ℝ) : 0 ≤ jump h x := by
  have e := advance G_reg S_mono p (show (0:ℝ) ≤ 1 by norm_num) x
  simpa only [one_mul,jump,inc,add_sub_cancel_right,sub_nonneg] using e

theorem fee_nonneg (p : 0 ≤ h) (s : 0 ≤ t) (x : ℝ) : 0 ≤ fee h t x :=
  add_nonneg (mul_nonneg (by linarith) (jump_nonneg p _)) (mul_nonneg s (jump_nonneg p _))

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.stretch_G
