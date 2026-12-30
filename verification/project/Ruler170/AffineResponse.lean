module

public import Ruler170.AffineConstant

/-!
# Exact cancellation of the linear remainder at zero variance
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

def Equation (u : Front) :=
  ∀ x ∈ Icc u.b 1, u.a * u.Y.val x + (Borel.both u.H u.Y).val x =
    u.W.val x + (right u.P u.W).val x

theorem acts (u : Front) (f : Test) (x : ℝ) (g : x < u.b) :
    (acting u.b f).val x = 0 := by
  change mask u.b x * _ = _
  rw [mask,indicator_of_notMem (show x ∉ Icc u.b 1 from fun e ↦ g.not_ge e.1),zero_mul]

variable {B : Source} {u : Front} (d : Domain B u) (h : u.V = 0)
include d h

theorem response (e : Equation u) (x : ℝ) (a : x ∈ Icc u.b 1) :
    (u.response Zero.tilt).val x = 0 := by
  rw [Front.response,Front.w₂,W,Y,q d h,sub_zero,simple d h]
  change -u.W.val x - (right u.P u.W).val x +
    (u.a * u.Y.val x + (Borel.both u.H u.Y).val x) = 0
  rw [e x a]
  ring

theorem cost_null (f : Test) : read f (cost u.b Zero.tilt (u.P₁ + u.β • u.ρ)) = 0 := by
  change read (acting u.b f) (corr Borel.origin _) = _
  rw [origin_left,add,scale,P₁ d h _ (acts u f),rho d h,
    tangent_null d _ (acts u f),mul_zero,add_zero]

variable (t : B.Ready)
include t

theorem debt_null (e : Equation u) : u.debt Zero.tilt = 0 := by
  apply detect
  intro f
  rw [Front.debt,minus,zeroA d h,scale,(read f).map_zero,mul_zero,sub_zero,Front.main,
    add,cost_null d h,add_zero,density,signed_read,Front.r₂,simple d h]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change (Icc _ _).indicator _ x * f.val x = 0
  by_cases a : x ∈ Icc u.b 1
  · rw [indicator_of_mem a]
    change ((u.r Zero.tilt).val x + u.β * (u.response Zero.tilt).val x) * _ = _
    rw [recurrence t d x a,response d h e x a,mul_zero,add_zero,zero_mul]
  rw [indicator_of_notMem a,zero_mul]

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.debt_null
