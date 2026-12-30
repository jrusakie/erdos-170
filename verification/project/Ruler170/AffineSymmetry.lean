module

public import Ruler170.AffineSlack

/-!
# Testing the slack against the even extension
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

theorem slack_even (u : Front) : flip u.S = u.S := by
  have E : flip Borel.interval = Borel.interval :=
    (reverse_lift (Bands.seg 1)).trans (lift_eq (Bands.flip_seg 1))
  rw [Front.S,_root_.map_sub flip,flip.map_add,flip.map_smul,flip.map_add,Borel.twice,Borel.mirror,E,
    add_comm (flip u.H)]

variable {B : Source} {u : Front} (t : B.Ready) (d : Domain B u)
include t d

theorem facts : B.Static u.a u.b u.h u.p := by
  obtain ⟨w,W⟩ := d.stationary
  exact t.model _ _ _ _ _ W d.variation

theorem vanishes (x : ℝ) (e : |x| < u.b) : u.W.val x = 0 := by
  rw [d.first]
  exact (facts t d).leftW x e

theorem right_test (x : ℝ) (e : x < u.b) : u.Y.val x = 0 := by
  rw [d.second]
  exact (facts t d).leftY x e

theorem w_zero : u.W.val 0 = 0 := vanishes t d _ (by rw [abs_zero]; exact start d)
theorem y_zero : u.Y.val 0 = 0 := right_test t d _ (start d)

theorem even (x : ℝ) : u.W.val (-x) = u.W.val x := by
  rw [d.first]
  exact (facts t d).even x

theorem W_slack : read u.W u.S = 0 := by
  have H : read (rising u.W) u.S = 0 := by
    refine slack d _ (fun x hx ↦ ?_)
    change (Ioi 0).indicator u.W.val x = 0
    by_cases h : 0 < x
    · rw [indicator_of_mem h,vanishes t d x (by rwa [abs_of_pos h])]
    rw [indicator_of_notMem h]
  have E := congrArg (fun f ↦ read f u.S) (branches (even t d) (w_zero t d))
  rw [read_add,← reverse_read,slack_even,H,add_zero] at E
  exact E.symm

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.W_slack
