module

public import Ruler170.AffineTangent

/-!
# The primal slack vanishes on the closed interval, including its endpoints
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

variable {B : Source} {u : Front} (d : Domain B u)
include d

theorem reflected (q : Test) (a : ∀ t, t < u.b → q.val t = 0) :
    read q (flip u.H) = 0 := by
  rw [reverse_read,Front.H,signed_read]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change u.h x * q.val (-x) = 0
  by_cases e : x ∈ Icc u.b 1
  · rw [a (-x) (by linarith only [start d,e.1]),mul_zero]
  rw [u.primal.off x e,zero_mul]

theorem slack (q : Test) (a : ∀ t, t < u.b → q.val t = 0) :
    read q u.S = 0 := by
  have H := u.primal.integrable
  have A := corr_int (f := u.hT) (g := u.hT) H H
  change Integrable (Stationary.corr u.h u.h) at A
  rw [Front.S,minus,add,scale,add,reflected d q a,add_zero,Front.H,
    pair_read u.primal u.primal,signed_read,← integral_const_mul,
    ← integral_add ((product H q).const_mul u.a) (product A q),sub_eq_zero,
    Borel.interval,evaluate,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  rcases lt_or_ge x u.b with l|l
  · rw [a x l]
    by_cases h : x ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem h,a x l]
      ring
    rw [indicator_of_notMem h]
    ring
  rcases le_or_gt x 1 with r|r
  · obtain ⟨w,W⟩ := d.stationary
    have H := W.1.eqn x ⟨l,r⟩
    change u.a * u.h x + Stationary.corr u.h u.h x = 1 at H
    rw [indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨by linarith only [l,start d],r⟩)]
    linear_combination q.val x * H
  rw [u.primal.off x (fun y ↦ r.not_ge y.2),past (start d) u.primal u.primal r,
    indicator_of_notMem (show x ∉ Icc (-1:ℝ) 1 from fun y ↦ r.not_ge y.2)]
  ring

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.slack
