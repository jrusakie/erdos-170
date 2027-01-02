module

public import Ruler170.GradientCost

/-!
# A signed jump supported on a translated or reflected line

Use the weight as a function of the input coordinate. It can be
extended by zero at unused points. No derivative at a crossing is
needed.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Jump where
  reflect : Bool
  offset : ℝ
  value : ℝ → ℝ
  meas : Measurable value
  cap : ℝ
  abs : ∀ t, |value t| ≤ cap

namespace Jump
variable (J : Jump) {f : ℝ → ℝ}

def line (y : ℝ) := if J.reflect then J.offset-y else y+J.offset
def inv (x : ℝ) := if J.reflect then J.offset-x else x-J.offset
def out (f : ℝ → ℝ) (x : ℝ) := f (J.inv x)*J.value (J.inv x)

theorem inv_line (y : ℝ) : J.inv (J.line y) = y := by
  cases h : J.reflect <;> simp [inv,line,h]

theorem line_inv (x : ℝ) : J.line (J.inv x) = x := by
  cases h : J.reflect <;> simp [inv,line,h]

theorem good : Good J.value := ⟨J.meas,J.cap,J.abs⟩

theorem signal (a : Signal f) : Signal (J.out f) := by
  have E := times a J.good
  obtain ⟨D,d⟩ := E.good.bdd
  have m : Measurable J.inv := by
    unfold inv
    cases h : J.reflect <;> simp <;> fun_prop
  refine ⟨⟨E.good.meas.comp m,D,fun t ↦ d (J.inv t)⟩,?_⟩
  unfold out
  cases h : J.reflect
  · simpa only [inv,h,Bool.false_eq_true,↓reduceIte] using E.first.comp_sub_right J.offset
  simpa only [inv,h,↓reduceIte] using E.first.comp_sub_left J.offset

theorem integral_inv (g : ℝ → ℝ) : (∫ t, g (J.inv t)) = ∫ t, g t := by
  cases h : J.reflect
  · simpa only [inv,h,Bool.false_eq_true,↓reduceIte] using integral_sub_right_eq_self g J.offset
  simpa only [inv,h,↓reduceIte] using integral_sub_left_eq_self g volume J.offset

theorem norm (a : Signal f) : Cost (J.out f) J.cap (Spectral.weight f) := by
  refine ⟨J.signal a,(abs_nonneg _).trans (J.abs 0),?_⟩
  have E := J.integral_inv (fun t ↦ (f t * J.value t)^2)
  unfold Spectral.weight out
  rw [E,← integral_const_mul]
  apply integral_mono (times a J.good).regular.second (a.regular.second.const_mul _)
  intro x
  change (f x * J.value x)^2 ≤ J.cap^2 * f x^2
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (J.abs x) 2) (sq_nonneg _)

end Jump
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Jump.norm
