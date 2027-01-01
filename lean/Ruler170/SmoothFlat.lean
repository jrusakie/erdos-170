module

public import Ruler170.SmoothOscillation

/-! Anulación exacta fuera de los intervalos usados por las tablas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

variable {u : Front} (e : Gap.Ends u)
include e

theorem before {y : ℝ} (h : |y| < 0.16) : (Law.flatLeft u).val y = 0 := by
  have E := h.trans e.start
  rw [Law.flatLeft,sub_val,scale_val,Law.jump_value,e.left _ E,
    ite_eq_right (not_le.mpr ((le_abs_self y).trans_lt E)),mul_zero,sub_zero]

theorem after (ub : u.b ≤ 0.1602) {y : ℝ} (h : 0.84 ≤ y) :
    (Law.flatRight u).val y = u.shape.val 1 - u.shape.val u.b := by
  have W : u.b ≤ y := by linarith only [ub,h]
  rw [Law.flatRight,add_val,sub_val,scale_val,scale_val,Law.afterOne_eq,Law.jump_value,
    ite_eq_left W,mul_one]
  rcases le_or_gt y 1 with q|q
  · rw [e.flat y ⟨by linarith only [e.start,h],q⟩,ite_eq_right q.not_gt,mul_zero,add_zero]
  rw [(ref_piece u).off y (fun a ↦ q.not_ge a.2),ite_eq_left q,mul_one]
  ring

theorem flat_o (j : Law.Trio) {y z : ℝ} (l : -0.07 ≤ y) (r : y ≤ 0.1)
    (h : |z| ≤ 0.055) : rem (Law.flatLeft u) j y z = 0 := by
  have A : |y| ≤ 0.1 := abs_le.mpr ⟨by linarith only [l],r⟩
  have P : |y+z| < 0.16 := (abs_add_le ..).trans_lt (by linarith only [A,h])
  have Q : |y-z| < 0.16 := (abs_sub ..).trans_lt (by linarith only [A,h])
  have Z (c : ℝ) (v : 0.16 ≤ c) : tent c z y = 0 := by
    rw [tent,max_eq_right]
    linarith only [neg_le_abs (y-c),r,h,v]
  rw [rem_eq,trio_second,Shift.second,before e P,before e Q,before e (by linarith only [A]),
    Z (edge knot) (by norm_num [edge,knot,B]),Z (edge (knot+knot)) (by norm_num [edge,knot,B]),
    Z (edge Spline.pivot) (by norm_num [edge,knot,Spline.pivot,B])]
  ring

theorem flat_i (ub : u.b ≤ 0.1602) (j : Law.Trio) {y z : ℝ} (l : 0.90 ≤ y)
    (h : |z| ≤ 0.055) : rem (Law.flatRight u) j y z = 0 := by
  have Z (c : ℝ) (v : c ≤ 0.84) : tent c z y = 0 := by
    rw [tent,max_eq_right]
    linarith only [le_abs_self (y-c),l,h,v]
  rw [rem_eq,trio_second,Shift.second,
    after e ub (by linarith only [l,(abs_le.mp h).1]),
    after e ub (by linarith only [l,(abs_le.mp h).2]),after e ub (by linarith only [l]),
    Z (edge knot) (by norm_num [edge,knot,B]),Z (edge (knot+knot)) (by norm_num [edge,knot,B]),
    Z (edge Spline.pivot) (by norm_num [edge,knot,Spline.pivot,B])]
  ring

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.flat_o
#check @Smooth.flat_i
#print axioms Smooth.flat_o
#print axioms Smooth.flat_i
