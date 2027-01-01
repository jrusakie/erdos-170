module

public import Ruler170.AffinePlain

/-!
# Normalisation from the variation alone

The recurrence for the even extension is only needed on [b,1].
Its pairing with p is minus one. Taking the positive half of the
variation gives the missing identity at the origin.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

def positive (u : Front) := rising u.W

variable {u : Front} {B : Source}

theorem restrict_positive {f : ℝ → ℝ} (hb : 0 < u.b) (v : Stationary.Piece u.b f) :
    read (positive u) (signed _ v.integrable) = read u.W (signed _ v.integrable) := by
  rw [signed_read,signed_read]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : x ∈ Icc u.b 1
  · have E : x ∈ Ioi 0 := hb.trans_le a.1
    change f x * (Ioi 0).indicator u.W.val x = _
    rw [indicator_of_mem E]
  rw [v.off x a,zero_mul,zero_mul]

variable (t : B.Ready) (d : Domain B u)
include t d

theorem restrict_pair :
    read (positive u) (corr u.H u.P + corr u.P u.H) = read u.W (corr u.H u.P) := by
  have E := congrArg (fun f ↦ read f (corr u.H u.P)) (branches (even t d) (w_zero t d))
  rw [read_add,← exchange u.P u.H] at E
  exact E

theorem identity :
    read u.W u.H + u.a * read u.W u.P + read u.W (corr u.H u.P) = 0 := by
  have V : ∀ x, x < u.b → (positive u).val x = 0 := by
    intro x h
    change (Ioi 0).indicator u.W.val x = 0
    by_cases g : 0 < x
    · rw [indicator_of_mem g,vanishes t d _ (by rwa [abs_of_pos g])]
    rw [indicator_of_notMem g]
  have E := tangent_null d (positive u) V
  have H : read (positive u) u.H = read u.W u.H := restrict_positive (start d) u.primal
  have P : read (positive u) u.P = read u.W u.P := restrict_positive (start d) u.slope
  rwa [tangent,add,add,scale,restrict_pair t d,H,P] at E

theorem recurrence (x : ℝ) (e : x ∈ Icc u.b 1) : (u.r Zero.tilt).val x = 0 := by
  have M := (facts t d).extend x ⟨e.1,e.2.trans (by norm_num)⟩
  rw [← d.first] at M
  have H : (right u.H u.W).val x = ∫ y, u.h y * u.W.val (x-y) :=
    low_eval (f := u.hT) u.primal.integrable u.W x
  rw [Front.r,W,Front.F,Switch.plus,Switch.smul,Switch.zero]
  change 1 - (u.a * u.W.val x + (right u.H u.W).val x) = 0
  rw [H,M,sub_self]

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.recurrence
