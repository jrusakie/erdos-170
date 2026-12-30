module

public import Ruler170.ReserveJointPrice

/-! Las dos primitivas de la estimación de fuerza sirven también para el término cúbico. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Wide

theorem balanced (x a b : ℝ) :
    |a*b| ≤ 0.125*(a^2*exp (4*x)) + 2*(b^2*exp (-4*x)) := by
  apply le_of_mul_le_mul_left _ (exp_pos (4*x))
  have E := sq_nonneg (|a| * exp (4*x)-4*|b|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at E
  have H := exp_add (4*x) (-4*x)
  rw [show 4*x+ -4*x = 0 by ring,exp_zero] at H
  rw [abs_mul]
  linarith only [E,congrArg (fun z ↦ b^2*z) H]

theorem flux_young (f g : Test) :
    |∫ x in Ioc (0.05:ℝ) 1, f.val x*g.val x| ≤
      0.125*Wide.weighted f 4 + 2*(flux g (-4) 1 - flux g (-4) 0.05) := by
  have H := (flux_int f 4 0.05 1).1
  have J := (flux_int g (-4) 0.05 1).1
  rw [← norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((H.const_mul 0.125).add (J.const_mul 2)) (ae_of_all _ (fun x ↦ ?_))).trans ?_
  · rw [norm_eq_abs]
    exact balanced x _ _
  rw [integral_add' (H.const_mul _) (J.const_mul _),integral_const_mul,
    integral_const_mul,← intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1),← flux_sub,
    ← flux_sub,Wide.weighted,← flux_sub]
  linarith only [flux_mono f 4 (show (1:ℝ) ≤ 1.11 by norm_num)]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem flux_translated {s : ℝ} (h : |s| ≤ 0.11) :
    flux (shift s u.Y) (-4) 1 - flux (shift s u.Y) (-4) 0.05 ≤
      exp (-4*s)*flux u.Y (-4) 1.16 := by
  have L : flux u.Y (-4) (0.05-s) = 0 := by
    rcases le_total 0 (0.05-s) with e|e
    · rw [← flux_flat e (f := u.Y) (fun x hx ↦ (y_bounds d).left x
        (by linarith only [(begin_bound d).1,hx.2,(abs_le.mp h).1])),flux_zero]
    rw [flux_flat e (f := u.Y) (fun x hx ↦ (y_bounds d).left x
      (by linarith only [(begin_bound d).1,hx.2])),flux_zero]
  have C : flux u.Y (-4) (1-s) - flux u.Y (-4) (0.05-s) ≤ flux u.Y (-4) 1.16 := by
    rw [L,sub_zero]
    exact flux_mono _ _ (by linarith only [(abs_le.mp h).1])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left C (exp_pos _).le)
  rw [flux_sub,flux_sub,← intervalIntegral.integral_comp_sub_right
    (fun x ↦ u.Y.val x ^ 2 * exp (-4*x)) (a := 0.05) (b := 1) s,← intervalIntegral.integral_const_mul]
  refine le_of_eq (intervalIntegral.integral_congr (fun x _ ↦ ?_))
  change u.Y.val (x-s)^2*exp (-4*x) = exp (-4*s)*(u.Y.val (x-s)^2*exp (-4*(x-s)))
  rw [show -4*x = -4*s+ -4*(x-s) by ring,exp_add]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.balanced
#check @Reserve.flux_young
#check @Reserve.flux_translated
#print axioms Reserve.balanced
#print axioms Reserve.flux_young
#print axioms Reserve.flux_translated
