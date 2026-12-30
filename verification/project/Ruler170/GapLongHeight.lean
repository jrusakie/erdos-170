module

public import Ruler170.GapRightCheck

/-! Control común de la pérdida en x y del valor de W en un punto posterior y. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

def chargeAt (u : Front) (x y : ℝ) :=
  u.W.val y - u.β*u.Y.val x + 1.3*max ((acting u.b u.shape).val x) 0

def heightAt (w : ℝ) := 0.055*(1+5.61*w)*(4.1*w+0.03382)

theorem height_suffices {w : ℝ} (h : 0 ≤ w) :
    0.16193 + 2.01*w + 5.2*w^2 + 0.037279 + 1.3*heightAt w ≤ 2*crossPrice w := by
  unfold heightAt crossPrice
  linarith only [h,sq_nonneg w]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem long_height {x y : ℝ} (q : x ≤ y) (l : u.b ≤ y) (r : y-u.b ≤ 0.16) :
    -(u.β*u.Y.val x) ≤ 0.037279 ∧ max ((acting u.b u.shape).val x) 0 ≤ heightAt (y-u.b) := by
  have n := sub_nonneg.mpr l
  have h : 0 ≤ heightAt (y-u.b) := by unfold heightAt; positivity
  change _ ∧ max (mask u.b x * u.shape.val x) 0 ≤ _
  rcases lt_or_ge x u.b with a|a
  · rw [(y_bounds d).left x a,mask,indicator_of_notMem
      (show x ∉ Icc u.b 1 from fun e ↦ a.not_ge e.1),mul_zero,zero_mul,neg_zero,max_self]
    exact ⟨by norm_num,h⟩
  have b := (begin_bound d).2
  have i : x ∈ Icc u.b 1 := ⟨a,by linarith only [b,q,r]⟩
  refine ⟨y_major d ⟨a,by linarith only [q,r,b]⟩,max_le ?_ h⟩
  have e : exp (4*(y-u.b)) ≤ 1 + 5.61*(y-u.b) :=
    exp_secant (by norm_num : (0:ℝ) < 0.16) ⟨n,r⟩
      (Wide.br1600.up.2.trans (by norm_num))
  have p := exp_le_exp.mpr (show 4*(x-u.b) ≤ 4*(y-u.b) by linarith only [q])
  have g : u.shape.val x ≤ 4.1*(y-u.b)+0.03382 := by
    linarith only [(abs_le.mp (Wide.ramp d i)).2,q,b]
  rw [mask,indicator_of_mem i,Borel.weight]
  exact (mul_le_mul_of_nonneg_left g (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.trans e)
      (by norm_num : (0:ℝ) ≤ 0.055)) (by positivity))

theorem below_jump {x y : ℝ} (q : x ≤ y) (h : -0.16 ≤ y) (r : y < u.b) :
    chargeAt u x y = 0 := by
  have a := q.trans_lt r
  have e := w_hole d (x := y) (abs_lt.mpr ⟨by linarith only [h,(begin_bound d).1],r⟩)
  have f : (acting u.b u.shape).val x = 0 := by
    change mask u.b x * u.shape.val x = 0
    rw [mask,indicator_of_notMem (show x ∉ Icc u.b 1 from fun z ↦ a.not_ge z.1),zero_mul]
  rw [chargeAt,e,f,(y_bounds d).left x a,max_self,mul_zero,mul_zero,sub_zero,add_zero]

theorem above_jump {x y : ℝ} (q : x ≤ y) (l : u.b ≤ y) (r : y-u.b ≤ 0.16) :
    chargeAt u x y ≤ 2*crossPrice (y-u.b) := by
  have e := long_height d q l r
  have h := w_major d (x := y) ⟨l,by linarith only [r,(begin_bound d).2]⟩
  unfold chargeAt
  linarith only [e.1,e.2,h,height_suffices (sub_nonneg.mpr l)]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.long_height
#check @Gap.below_jump
#check @Gap.above_jump
#print axioms Gap.long_height
#print axioms Gap.below_jump
#print axioms Gap.above_jump
