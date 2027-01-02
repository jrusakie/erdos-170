module

public import Ruler170.ShareCover

/-!
# The two lines in the quadratic form

A difference kernel sees x-y. A sum kernel sees x+y. In the
latter case moving one profile to the other variable requires
reflection, so there is an evenness hypothesis.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def dif (f W : ℝ → ℝ) (x : ℝ) := ∫ y, f y * W (x-y)
def lin (f h : ℝ → ℝ) (x : ℝ) := ∫ y, f y * h (x+y)
def line (ν : X) (h : Test) := rev (slice ν h)

variable {f : ℝ → ℝ} (a : Signal f) (W : Test) (x : ℝ)

theorem read_dif : (right (signed f a.first) W).val x = dif f W.val x := by
  rw [← right_read,signed_read,dif]
  simp only [mirrorAt_apply]

theorem read_lin : (line (signed f a.first) W).val x = lin f W.val x := by
  change read (shift (-x) W) (signed f a.first) = _
  rw [signed_read]
  change (∫ y, f y * W.val (y- -x)) = _
  simp only [lin,sub_neg_eq_add,add_comm x]

include a in
theorem lin_good : Good (lin f W.val) := by
  have E : lin f W.val = (line (signed f a.first) W).val := (funext (read_lin a W)).symm
  exact E.symm ▸ good _

include a in
theorem dif_good : Good (dif f W.val) := by
  have E : dif f W.val = (right (signed f a.first) W).val := (funext (read_dif a W)).symm
  exact E.symm ▸ good _

variable (μ : Measure ℝ) [IsFiniteMeasure μ]
include a

theorem spread_dif :
    spread μ (dif f W.val) x = dif (spread μ f) W.val x := by
  let g : Test := mirrorAt x W
  have E := left_dot μ a (good g)
  change _ = ∫ y, spread μ f y * W.val (x-y)
  have e : (fun y ↦ W.val (x-y)) = g.val := (funext (mirrorAt_apply x W)).symm
  change _ = dot (spread μ f) (fun y ↦ W.val (x-y))
  rw [e,E,spread]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with t
  unfold g
  rw [mirrorAt_apply,show x-(t+z) = x-z-t by ring]

theorem spread_lin (even : μ.map Neg.neg = μ) :
    spread μ (lin f W.val) x = lin (spread μ f) W.val x := by
  let g : Test := ⟨fun y ↦ W.val (x+y),(good W).comp (measurable_const.add measurable_id)⟩
  have b := overlap_good a.first (good g)
  have c := integral_map (μ := μ) measurable_neg.aemeasurable b.meas.aestronglyMeasurable
  rw [even] at c
  change _ = dot (spread μ f) g.val
  rw [left_dot μ a (good g),c,spread]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with t
  change f t*W.val (x-z+t) = f t*W.val (x+(t+ -z))
  rw [show x-z+t = x+(t+ -z) by ring]

end Ruler170.Forms
#print axioms Ruler170.Forms.spread_lin
