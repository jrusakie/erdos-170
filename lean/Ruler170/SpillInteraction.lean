module

public import Ruler170.SpillUniform

/-! Una sola tarifa para la interacción del exceso, sin máximos en dos variables. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

theorem exp_far : exp 3.16 ≤ 24 := by
  have H := pow_le_pow_left₀ (exp_pos _).le Enclose.exp_unit 3
  have D := exp_bound_div_one_sub_of_interval (x := 0.16) (by norm_num) (by norm_num)
  rw [show (3.16:ℝ) = (3:ℕ)*1 + 0.16 by norm_num,Real.exp_add,Real.exp_nat_mul]
  exact (mul_le_mul H D (exp_pos _).le (by norm_num)).trans (by norm_num)

variable {A : Axes} {Z : Test} {u : Front} (d : Domain (exactSource A Z) u)

include d

theorem loss_cap (k : Tilt) {t e : ℝ} (h : t ≤ 0.89) (m : exp (4*(t+0.11-u.b)) ≤ e) :
    (u.loss k).val t ≤ 0.0715*e*1.633 + 0.043484 := by
  have ep := (exp_pos _).trans_le m
  have c : (u.low k).val t ≤ 1.3*(0.055*e*1.633) := by
    apply tilted_upper (by positivity)
    intro z hz
    change mask u.b (t-z) * u.shape.val (t-z) ≤ _
    have U : mask u.b (t-z) ≤ 0.055*e := by
      unfold mask
      by_cases a : t-z ∈ Icc u.b 1
      · rw [indicator_of_mem a,Borel.weight]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (exp_le_exp.mpr (by linarith only [hz.1])).trans m
      rw [indicator_of_notMem a]
      positivity
    exact (mul_le_mul_of_nonneg_left (shape_cap d _) (mask_pos _ _)).trans
      (mul_le_mul_of_nonneg_right U (by norm_num))
  have p := mul_le_mul (beta_cap d) (Z_cap d k h) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at p
  rw [Front.loss,sub_val,scale_val]
  linarith only [(abs_le.mp p).1,c]

theorem fixed_interaction (k : Tilt) {t : ℝ} (ht : t ∈ Icc u.b 1) :
    Interaction u k t 0.00538 := by
  have b := (begin_bound d).1
  refine ⟨by norm_num,?_⟩
  intro x hx
  have W := U_cap d k (t := t-x) (by linarith only [b,ht.1,hx.2])
    (by linarith only [b,ht.2,hx.1])
  have X : x-t ≤ 0.89 := by linarith only [hx.2,ht.1,b]
  rcases le_or_gt x 0.20 with l | l
  · rw [loss_zero d k (by linarith only [l,b,ht.1])]
    linarith only [W,toll_lower ⟨b.trans hx.1,hx.2⟩]
  rcases le_or_gt x 0.4 with h | h
  · have D := loss_cap d k X ((exp_le_exp.mpr (by linarith only [h,ht.1,b])).trans Enclose.exp_unit)
    have T : 203 ≤ toll x := by
      unfold toll
      linarith only [loss_later ⟨l.le,hx.2⟩]
    linarith only [D,T,W]
  have D := loss_cap d k X ((exp_le_exp.mpr (by linarith only [hx.2,ht.1,b])).trans exp_far)
  linarith only [W,D,far_weight h.le hx.2]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @exp_far
#check @loss_cap
#check @fixed_interaction
#print axioms exp_far
#print axioms loss_cap
#print axioms fixed_interaction
