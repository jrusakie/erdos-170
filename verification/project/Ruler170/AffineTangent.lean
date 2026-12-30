module

public import Ruler170.AffineOriented

/-!
# Vanishing of the first variation against all tests supported on the right
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

def tangent (u : Front) :=
  u.H + u.a • u.P + (corr u.H u.P + corr u.P u.H)

theorem pair_read {a c : ℝ → ℝ} {b : ℝ} (A : Stationary.Piece b a)
    (C : Stationary.Piece b c) (q : Test) :
    read q (corr (signed a A.integrable) (signed c C.integrable)) =
      ∫ x, Stationary.corr a c x * q.val x :=
  corr_read (f := ⟨a,A.meas,A.bdd⟩) (g := ⟨c,C.meas,C.bdd⟩) A.integrable C.integrable q

variable {B : Source} {u : Front} (d : Domain B u)
include d

theorem start : 0 < u.b := by
  obtain ⟨w,W⟩ := d.stationary
  exact lt_of_lt_of_le (by norm_num) (Stationary.axis_bounds W.1.start).1

theorem extended (x : ℝ) (e : u.b ≤ x) :
    u.h x + u.a * u.p x +
      (Stationary.corr u.h u.p x + Stationary.corr u.p u.h x) = 0 := by
  by_cases a : x ≤ 1
  · have H := d.variation.eqn x ⟨e,a⟩
    unfold Stationary.linear at H
    linarith only [H]
  have z : x ∉ Icc u.b 1 := fun k ↦ a k.2
  rw [u.primal.off x z,u.slope.off x z,past (start d) u.primal u.slope (lt_of_not_ge a),
    past (start d) u.slope u.primal (lt_of_not_ge a)]
  ring

theorem tangent_null (q : Test) (a : ∀ t, t < u.b → q.val t = 0) :
    read q (tangent u) = 0 := by
  have H := u.primal.integrable
  have P := u.slope.integrable
  have A := corr_int (f := u.hT) (g := u.pT) H P
  have C := corr_int (f := u.pT) (g := u.hT) P H
  change Integrable (Stationary.corr u.h u.p) at A
  change Integrable (Stationary.corr u.p u.h) at C
  rw [tangent,add,add,scale,add,Front.H,Front.P,
    pair_read u.primal u.slope,pair_read u.slope u.primal,
    signed_read,signed_read,← integral_const_mul]
  have E := (product H q).add ((product P q).const_mul u.a)
  have F := (product A q).add (product C q)
  rw [← integral_add (product H q) ((product P q).const_mul u.a),
    ← integral_add (product A q) (product C q)]
  refine (integral_add E F).symm.trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change u.h x * q.val x + u.a * (u.p x * q.val x) +
    (Stationary.corr u.h u.p x * q.val x + Stationary.corr u.p u.h x * q.val x) = 0
  rcases lt_or_ge x u.b with l|l
  · rw [a x l]
    ring
  linear_combination q.val x * extended d x l

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.tangent_null
