module

public import Ruler170.SmoothSites

/-! Identidades puntuales para las ventanas, antes de estimar el error regular. -/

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

theorem step_at (b : ℝ) : Gap.step b = shift b Law.step := by
  apply Subtype.ext
  funext x
  change (Ici b).indicator (fun _ ↦ (1:ℝ)) x =
    (Ici 0).indicator (fun _ ↦ (1:ℝ)) (x-b)
  simp only [indicator,mem_Ici,sub_nonneg]

theorem back_at {t : ℝ} (p : 0 ≤ t) (x : ℝ) :
    (backTest t).val x = Law.afterOne.val (x+t) - Law.afterOne.val x := by
  rw [Law.afterOne_eq,Law.afterOne_eq]
  change (Ioc (1-t) 1).indicator (fun _ ↦ (1:ℝ)) x = _
  have E : x ∈ Ioc (1-t) 1 ↔ 1 < x+t ∧ ¬ 1 < x := by
    rw [mem_Ioc,sub_lt_iff_lt_add,not_lt]
  simp only [indicator,E]
  split_ifs <;> first | norm_num1; done | linarith | (exfalso; tauto)

variable (u : Front) {t : ℝ} (p : 0 ≤ t)
include p

theorem plain_left (x : ℝ) :
    (leftBase u t).val x = (Law.flatLeft u).val x - (Law.flatLeft u).val (x-t) := by
  simp only [leftBase,Law.flatLeft,Gap.rise_step u p,step_at,sub_val,scale_val]
  change u.adjusted.val x - u.adjusted.val (x-t) -
      u.adjusted.val u.b*(Law.step.val (x-u.b) - Law.step.val (x-t-u.b)) =
    u.adjusted.val x - u.adjusted.val u.b*Law.step.val (x-u.b) -
      (u.adjusted.val (x-t) - u.adjusted.val u.b*Law.step.val (x-t-u.b))
  ring

theorem plain_right (x : ℝ) :
    (rightBase u t).val x = (Law.flatRight u).val (x+t) - (Law.flatRight u).val x +
      u.shape.val u.b * (Law.step.val (x+t-u.b) - Law.step.val (x-u.b)) := by
  simp only [rightBase,Law.flatRight,add_val,sub_val,scale_val,back_at p]
  rw [show (shift (-t) u.shape).val x = u.shape.val (x+t) by
    exact congrArg u.shape.val (sub_neg_eq_add x t)]
  change u.shape.val (x+t) - u.shape.val x +
    u.shape.val 1 * (Law.afterOne.val (x+t)-Law.afterOne.val x) =
    u.shape.val (x+t) - u.shape.val u.b*Law.step.val (x+t-u.b) +
    u.shape.val 1 * Law.afterOne.val (x+t) -
    (u.shape.val x - u.shape.val u.b*Law.step.val (x-u.b) + u.shape.val 1 * Law.afterOne.val x) +
    u.shape.val u.b * (Law.step.val (x+t-u.b) - Law.step.val (x-u.b))
  ring

theorem left_second (x z : ℝ) :
    Shift.second (leftBase u t).val x z =
      Shift.second (Law.flatLeft u).val x z - Shift.second (Law.flatLeft u).val (x-t) z := by
  simp only [Shift.second,plain_left u p]
  rw [show x+z-t = x-t+z by ring,show x-z-t = x-t-z by ring]
  ring

theorem right_second (x z : ℝ) :
    Shift.second (rightBase u t).val x z =
      Shift.second (Law.flatRight u).val (x+t) z - Shift.second (Law.flatRight u).val x z +
        u.shape.val u.b * (stair z (x-(u.b-t)) - stair z (x-u.b)) := by
  simp only [stair,zig_val,Shift.second,plain_right u p]
  rw [show x+z+t = x+t+z by ring,show x-z+t = x+t-z by ring,
    show x+t+z-u.b = x-(u.b-t)+z by ring,show x+t-z-u.b = x-(u.b-t)-z by ring,
    show x+z-u.b = x-u.b+z by ring,show x-z-u.b = x-u.b-z by ring,
    show x+t-u.b = x-(u.b-t) by ring]
  ring

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.back_at
#check @Smooth.left_second
#check @Smooth.right_second
#print axioms Smooth.back_at
#print axioms Smooth.left_second
#print axioms Smooth.right_second
