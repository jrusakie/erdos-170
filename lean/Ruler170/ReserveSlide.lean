module

public import Ruler170.ReserveJumpW

/-! Trasladar la prueba en la correlación para cargar el incremento a h. -/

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



open Gap

theorem over_right (r s : X) (f : Test) (t : ℝ) :
    (Borel.slice (Borel.corr r s) f).val t = (Borel.slice s (right r f)).val t := by
  rw [← left_read,← left_read,right_translate,read_right]

theorem over_left (r s : X) {f : Test} (e : ∀ t, f.val (-t) = f.val t) (t : ℝ) :
    (Borel.slice (Borel.corr r s) f).val t = (Borel.slice r (right s f)).val (-t) := by
  have E : rev (shift t f) = shift (-t) f := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change f.val (-x-t) = f.val (x- -t)
    rw [show -x-t = -(x- -t) by ring,e]
  rw [← over_right,← left_read,← left_read,Borel.exchange,E]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem hp_second {x z : ℝ} (m : |x|+|z| ≤ 0.16) :
    |Shift.second (Borel.slice (Borel.corr u.H u.P) u.W).val x z| ≤ 76.8*z^2 := by
  have E : Shift.second (Borel.slice (Borel.corr u.H u.P) u.W).val x z =
      Shift.second (Borel.slice u.H (right u.P u.W)).val (-x) z := by
    simp only [Shift.second,over_left u.H u.P (extended d).even,
      show -(x+z) = -x-z by ring,show -(x-z) = -x+z by ring]
    ring
  rw [E,← Shift.second_abs,← sq_abs z,show (76.8:ℝ) = 3.2*24 by norm_num]
  apply slice_smooth u.primal (abs_nonneg z) (h_shift d (abs_nonneg _)) (by norm_num)
  intro y hy
  exact kappa_step d (abs_nonneg _) (by linarith only [hy.1,m,neg_le_abs x,(begin_bound d).1])
    (by linarith only [hy.2,m,le_abs_self x])

theorem productY_second {x z : ℝ} (m : |x|+|z| ≤ 0.16) :
    |Shift.second (Borel.slice (pair u) u.Y).val x z| ≤ 71.68*z^2 := by
  have E : (Borel.slice (pair u) u.Y).val = (Borel.slice u.H (right u.H u.Y)).val :=
    funext (over_right u.H u.H u.Y)
  rw [E,← Shift.second_abs,← sq_abs z,show (71.68:ℝ) = 3.2*22.4 by norm_num]
  apply slice_smooth u.primal (abs_nonneg z) (h_shift d (abs_nonneg _)) (by norm_num)
  intro y hy
  have F (s : ℝ) (q : |s| ≤ 1) : |u.Y.val s| ≤ 7 := by
    rcases le_or_gt u.b s with h|h
    · exact (y_bounds d).size s ⟨h,(le_abs_self _).trans q⟩
    rw [(y_bounds d).left s h,abs_zero]
    norm_num
  exact (h_convolution d (x := y-x) (abs_nonneg z)
    (by linarith only [hy.1,m,le_abs_self x,(begin_bound d).1])
    (by linarith only [hy.2,m,neg_le_abs x]) _ (by norm_num) F).trans_eq (by ring)

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.over_right
#check @Reserve.over_left
#check @Reserve.hp_second
#check @Reserve.productY_second
#print axioms Reserve.over_right
#print axioms Reserve.over_left
#print axioms Reserve.hp_second
#print axioms Reserve.productY_second
