module

public import Ruler170.LawBill

/-! Separación exacta de las dos funciones continuas y los escalones, también en los átomos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


/-- El escalón en 1 excluye el propio punto 1. -/
def afterOne : Test := fixed 1 - mirrorAt 1 step

theorem afterOne_eq (x : ℝ) : afterOne.val x = if 1 < x then 1 else 0 := by
  rw [afterOne,sub_val,fixed_val,mirrorAt_apply]
  by_cases h : 1 < x
  · simp [step,Branches.window,h,h.not_ge]
  simp [step,Branches.window,h,not_lt.mp h]

def flatLeft (u : Front) :=
  u.adjusted - u.adjusted.val u.b • shift u.b step

def flatRight (u : Front) :=
  u.shape - u.shape.val u.b • shift u.b step + u.shape.val 1 • afterOne

def smooth {k : Tilt} (p : Profiles k) (u : Front) :=
  contours p u.b (mean u.law (flatLeft u) - flatLeft u)
    (flatRight u - mean u.law (flatRight u))

theorem open_error (u : Front) (a : u.law.real univ = 1) (e : u.law.map Neg.neg = u.law) :
    mean u.law afterOne - afterOne = -mirrorAt 1 (impulse u) := by
  have E : rev (impulse u) = rev (mean u.law step) - rev step := rfl
  rw [afterOne,mirrorAt,Means.sub,Switch.const _ a,Means.translate,Means.reflect _ _ e,
    mirrorAt,E,map_sub]
  abel

variable {k : Tilt} (p : Profiles k) (u : Front)

theorem jump_valid : Shares.Valid (jumps p u) := fun i ↦
  plus (site_valid p _ _ _ _ _ i) (site_valid p _ _ _ _ _ i)

theorem smooth_valid : Shares.Valid (smooth p u) := contour_valid p _ _ _

theorem peel (a : u.law.real univ = 1) (e : u.law.map Neg.neg = u.law) :
    lawSignals u p = jumps p u + smooth p u := by
  unfold lawSignals jumps joint site smooth
  rw [← contours_add,← contours_add]
  congr 1
  · rw [flatLeft,Means.sub,Means.smul,Means.translate,impulse,map_sub,smul_sub,zero_smul]
    abel
  have O := open_error u a e
  rw [mirrorAt] at O
  rw [flatRight,Means.add,Means.sub,Means.smul,Means.smul,Means.translate,
    ← neg_eq_iff_eq_neg.mpr O,impulse,map_sub]
  apply Subtype.ext
  funext x
  simp only [scale_val,add_val,sub_val,neg_sub]
  ring

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.afterOne_eq
#check @Law.open_error
#check @Law.jump_valid
#check @Law.smooth_valid
#check @Law.peel
#print axioms Law.afterOne_eq
#print axioms Law.open_error
#print axioms Law.jump_valid
#print axioms Law.smooth_valid
#print axioms Law.peel
