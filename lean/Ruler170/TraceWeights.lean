module

public import Ruler170.TraceSlide

/-!
# The linear and hyperbolic weights for a slice

For positive slice width the weight factors into a central
value and an expression depending only on the width.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def Weight (w g : ℝ → ℝ) :=
  ∀ c s d : ℝ, 0 < d → (∫ x in (c+s-d)/2..(c+s+d)/2, w (2*x-s)) = w c * g d

def linear (d : ℝ) := d
def hyper (d : ℝ) := sinh (2*d)/2

theorem plain : Weight (fun _ ↦ 1) linear := by
  intro c s d _
  rw [linear,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem weight_exp (z : ℝ) : Weight (fun r ↦ exp (-2*(r-z))) hyper := by
  intro c s d _
  have E (t : ℝ) : HasDerivAt (fun x ↦ -exp (-2*(2*x-s-z))/4) (exp (-2*(2*t-s-z))) t := by
    convert ((((((hasDerivAt_id' t).const_mul 2).sub_const s).sub_const z).const_mul
      (-2)).exp.neg.div_const 4) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ -exp (-2*(2*x-s-z))/4) (fun u _ ↦ E u) (Continuous.intervalIntegrable
      (by fun_prop) _ _),hyper,Real.sinh_eq,
      show -2*(2*((c+s+d)/2)-s-z) = -2*(c-z) + -(2*d) by ring,
      show -2*(2*((c+s-d)/2)-s-z) = -2*(c-z) + 2*d by ring,exp_add,exp_add]
  ring

theorem weight_cosh : Weight (fun r ↦ cosh (2*r)) hyper := by
  intro c s d _
  have E (t : ℝ) : HasDerivAt (fun x ↦ sinh (2*(2*x-s))/4) (cosh (2*(2*t-s))) t := by
    convert (((((hasDerivAt_id' t).const_mul 2).sub_const s).const_mul 2).sinh.div_const 4)
      using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ sinh (2*(2*x-s))/4) (fun u _ ↦ E u) (Continuous.intervalIntegrable
      (by fun_prop) _ _),hyper,show 2*(2*((c+s+d)/2)-s) = 2*c+2*d by ring,
      show 2*(2*((c+s-d)/2)-s) = 2*c-2*d by ring,sinh_add,sinh_sub]
  ring

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.weight_cosh
