module

public import Ruler170.TraceSign

/-!
# Dimensions of the two weights before symmetrisation
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

variable {x y : ℝ} (b : ℝ)

theorem weighted (x : ℝ) :
    √(Borel.weight b x) = √0.055 * exp (2*(x-b)) := by
  rw [Borel.weight,sqrt_mul (by norm_num),← exp_half,show 4*(x-b)/2 = 2*(x-b) by ring]

theorem inv_eq (p : x ∈ mesh) :
    (invRoot b).val x = (√0.055 * exp (2*(x-b)))⁻¹ := by
  rw [← weighted]
  exact indicator_of_mem p (fun y ↦ (√(Borel.weight b y))⁻¹)

theorem pos_eq (p : x ∈ mesh) :
    (posRoot b).val x = √0.055 * exp (2*(x-b)) := by
  rw [← weighted]
  exact indicator_of_mem p (fun y ↦ √(Borel.weight b y))

theorem pair_root (p : x ∈ mesh) (q : y ∈ mesh) :
    (invRoot b).val x * (invRoot b).val y = exp (-2*(x+y-2*b))/0.055 := by
  rw [inv_eq b p,inv_eq b q,← mul_inv,
    mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num),← exp_add,
    show -2*(x+y-2*b) = -(2*(x-b)+2*(y-b)) by ring,exp_neg]
  simp [div_eq_mul_inv,mul_comm]

theorem ratio_root (p : x ∈ mesh) (q : y ∈ mesh) :
    (posRoot b).val x * (invRoot b).val y = exp (2*(x-y)) := by
  rw [pos_eq b p,inv_eq b q,← div_eq_mul_inv,
    mul_div_mul_left _ _ (by positivity),← exp_sub,show 2*(x-b)-2*(y-b) = 2*(x-y) by ring]

theorem diff_val (p : x ∈ mesh) (q : y ∈ mesh) (U : Test) :
    (diffBlock b U).val x y = exp (-2*(x+y-2*b))/0.055 * U.val (x-y) := by
  simp only [diffBlock,block,pair_root b p q]

theorem line_val (p : x ∈ mesh) (q : y ∈ mesh) (U : Test) :
    (lineBlock b U).val x y = exp (2*(x-y)) * U.val (x+y) := by
  simp only [lineBlock,block,ratio_root b p q]

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.pair_root
