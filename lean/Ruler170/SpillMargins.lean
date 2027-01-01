module

public import Ruler170.SpillResult

/-! Cotas racionales del pago restante, con un salto dentro del soporte. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Harmonic (freq freq_pos)

/-- w es el suelo para el peso, d para el peso multiplicado por el coeficiente libre. -/
structure Margin (t w d : ℝ) : Prop where
  wpos : 0 < w
  dpos : 0 < d
  weight : w ≤ toll t
  budget : d + tariff t ≤ toll t * 0.01001

theorem upper_direct {b t a : ℝ} (hb : 0 ≤ b) (h : b ≤ t) (ha : 0 ≤ a)
    (e : 1 ≤ a*(1+2*b+(2*b)^2/2+(2*b)^3/6+(2*b)^4/24+(2*b)^5/120)) :
    exp (-2*t) ≤ a := by
  have E := sum_le_exp_of_nonneg (show 0 ≤ 2*b by positivity) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at E
  have r := exp_le_exp.mpr (show 2*b ≤ 2*t by linarith only [h])
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [e,mul_le_mul_of_nonneg_left (E.trans r) ha]

theorem upper_reflect {t u a : ℝ} (h : t ≤ u)
    (ha : 0 ≤ a) (c : (2*(u-0.2102))^2 < 1)
    (e : 1 ≤ a^2*(1-(2*(u-0.2102))^2)) : overlap t ≤ a := by
  unfold overlap
  split
  · exact ha
  rename_i l
  let z := 2*(u-0.2102)
  have he : |2*(t-0.2102)| ≤ |z| := by
    apply le_trans _ (le_abs_self z)
    unfold z
    exact abs_le.mpr ⟨by linarith only [l,h],by linarith only [l,h]⟩
  apply (cosh_le_cosh.mpr he).trans
  have p : 0 ≤ z := by unfold z; linarith only [h,l]
  have F := pow_le_pow_left₀ (sinh_nonneg_iff.mpr p) (tanh_form p) 2
  rw [mul_pow,sinh_sq] at F
  apply le_of_sq_le_sq _ ha
  apply le_of_mul_le_mul_right _ (show 0 < 1-z^2 from sub_pos.mpr c)
  exact le_trans (by linarith only [F] : cosh z ^ 2 * (1-z^2) ≤ 1) e

theorem far_weight {t : ℝ} (h : 0.4 ≤ t) (e : t ≤ 1) : 655 ≤ toll t := by
  have c : cos (freq*t) ≤ cos freq := by
    by_cases q : freq*t ≤ π
    · rw [← cos_sub_two_pi freq,← cos_neg (freq-2*π)]
      apply cos_le_cos_of_nonneg_of_le_pi _ q
      · unfold freq
        linarith only [Real.pi_lt_d4,h]
      linarith only [Harmonic.band.2.1]
    rw [← cos_sub_two_pi (freq*t),← cos_sub_two_pi freq,
      ← cos_neg (freq*t-2*π),← cos_neg (freq-2*π)]
    apply cos_le_cos_of_nonneg_of_le_pi
    · linarith only [Harmonic.band.2.1]
    · linarith only [q]
    linarith only [mul_le_of_le_one_right freq_pos.le e]
  unfold toll Harmonic.loss Harmonic.score
  linarith only [c,Harmonic.cosine.2]

theorem far_margin {t : ℝ} (h : 0.4 ≤ t) (e : t ≤ 1) : Margin t 655 3.575 := by
  have f := far_weight h e
  have d : exp (-2*t) ≤ 0.45 := upper_direct (by norm_num) h (by norm_num) (by norm_num)
  have r : overlap t ≤ 2.53 := by
    rw [overlap,ite_eq_right (by linarith only [h])]
    exact Shares.reflected (abs_le.mpr ⟨by linarith only [h],by linarith only [e]⟩)
  refine ⟨by norm_num,by norm_num,f,?_⟩
  unfold tariff
  linarith only [d,r,f]

theorem middle_weight {x b y w : ℝ} (p : 0 ≤ b) (q : 0 ≤ y)
    (lo : y ≤ freq*b/2 - (freq*b/2)^3/6) (hi : 2*y^2 ≤ 1)
    (z : w ≤ 1077*y^2) (l : b ≤ x) (h : x ≤ 1) : w ≤ toll x := by
  unfold toll
  linarith only [z,loss_floor p q lo hi ⟨l,h⟩]

theorem at_jump {t : ℝ} (l : 0.2102 ≤ t) (h : t ≤ 0.22) : Margin t 222.6 0.569 := by
  have f : 222.6 ≤ toll t := middle_weight (y := 0.4547) (by norm_num) (by norm_num)
    (by norm_num [freq]) (by norm_num) (by norm_num) l (by linarith only [h])
  have d : exp (-2*t) ≤ 0.658 := upper_direct (by norm_num) l (by norm_num) (by norm_num)
  have r : overlap t ≤ 1.001 := upper_reflect h (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num,by norm_num,f,?_⟩
  unfold tariff
  linarith only [d,r,f]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @upper_direct
#check @upper_reflect
#check @far_margin
#check @at_jump
#print axioms upper_direct
#print axioms upper_reflect
#print axioms far_margin
#print axioms at_jump
