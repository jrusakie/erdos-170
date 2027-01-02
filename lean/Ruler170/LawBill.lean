module

public import Ruler170.LawJump

/-! Las tres amplitudes de salto en los dos extremos del parámetro. -/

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


open Stationary Stationary.Solution

theorem right_weight {b : ℝ} (h : 0.16019 ≤ b) : Borel.weight b 1 ≤ 1.584 := by
  have B : Wide.Bracket 0.83981 28.75 28.8 0.034 0.035 := by
    apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]
  have E := (exp_le_exp.mpr (by linarith only [h] : 4*(1-b) ≤ 4*0.83981)).trans B.up.2
  rw [Borel.weight]
  linarith only [E]

theorem fee_both {b x y z r v : ℝ} (h : 0.16019 ≤ b)
    (a : |x| ≤ r) (c : |y| ≤ 0.034) (d : |z| ≤ v) :
    fee b b x y + fee b 1 0 z ≤ 1.09*(r^2/0.055+0.034^2*0.055+v^2*1.584)+2*r*0.034 := by
  have H := mul_le_mul a c (abs_nonneg _) ((abs_nonneg _).trans a)
  rw [← abs_mul] at H
  have X := pow_le_pow_left₀ (abs_nonneg _) a 2
  have Y := pow_le_pow_left₀ (abs_nonneg _) c 2
  have Z := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs] at X Y Z
  have T := mul_le_mul Z (right_weight h) (weight_pos _ _).le (sq_nonneg _)
  have L : Borel.weight b b = 0.055 := by simp [Borel.weight]
  rw [fee,fee,L,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
  have D := div_le_div_of_nonneg_right X (by norm_num : (0:ℝ) ≤ 0.055)
  linarith only [D,Y,T,(abs_le.mp H).1]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem level_bounds {β : ℝ} (a : |β| ≤ 0.006212) :
    |(atBeta u β).adjusted.val u.b - Gap.beginX β| ≤ 2e-12 ∧
    |(atBeta u β).shape.val u.b| ≤ 0.034 ∧
    |(atBeta u β).shape.val 1 - Gap.tip β| ≤ 6e-12 := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  have l := a.trans (by norm_num : (0.006212:ℝ) ≤ 1)
  have e := Gap.begin_error S P l
  have r := Gap.tip_error S l
  rw [Gap.Y_eq S P (axis_one S.1.start)] at e
  refine ⟨?_,?_,?_⟩
  · rw [exactSource_eq A Z S P] at d
    change |u.W.val u.b - β*u.Y.val u.b - Gap.beginX β| ≤ _
    rw [d.first,d.second]
    change |S.extension.val u.b - β*(S.answerY P).val u.b - Gap.beginX β| ≤ _
    rwa [S.extension_on S.1.start_pos.le (axis_one S.1.start)]
  · change |u.h u.b + β*u.p u.b| ≤ _
    rw [S.1.boundary,zero_add,abs_mul]
    exact (mul_le_mul a (S.p_top P u.b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · change |(basisOf S P β).shape.val 1 - Gap.tip β| ≤ _
    rwa [Gap.shape_last S P β ⟨by linarith only [S.1.start_pos],le_rfl⟩]

theorem bills : Edges fun β ↦ jumpBill (atBeta u β) ≤ 5.12 := by
  constructor
  · obtain ⟨h,q,s⟩ := level_bounds d (β := -0.004679) (by norm_num)
    unfold Gap.beginX at h
    unfold Gap.tip Gap.inverse Gap.inverseSq at s
    exact (fee_both (begin_bound d).1 (x := (atBeta u (-0.004679)).adjusted.val u.b)
      (z := (atBeta u (-0.004679)).shape.val 1) (r := 0.135) (v := 1.609)
      (by rw [abs_le]; constructor <;> linarith only [abs_le.mp h]) q
      (by rw [abs_le]; constructor <;> linarith only [abs_le.mp s])).trans (by norm_num)
  obtain ⟨h,q,s⟩ := level_bounds d (β := 0.006212) (by norm_num)
  unfold Gap.beginX at h
  unfold Gap.tip Gap.inverse Gap.inverseSq at s
  exact (fee_both (begin_bound d).1 (x := (atBeta u 0.006212).adjusted.val u.b)
    (z := (atBeta u 0.006212).shape.val 1) (r := 0.199) (v := 1.581)
    (by rw [abs_le]; constructor <;> linarith only [abs_le.mp h]) q
    (by rw [abs_le]; constructor <;> linarith only [abs_le.mp s])).trans (by norm_num)

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.right_weight
#check @Law.fee_both
#check @Law.level_bounds
#check @Law.bills
#print axioms Law.right_weight
#print axioms Law.fee_both
#print axioms Law.level_bounds
#print axioms Law.bills
