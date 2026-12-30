module

public import Ruler170.LaplaceTrace

/-!
# Scalar tests for a disk at a rational complex point
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches.Trees.Turn SparseRulers

def numerator (s z : ℂ) := 1 - z^2 + 0.43677664*s*z
def proxy (T : Trace) : ℂ := T.last.val / Gaussian.unit

theorem proxy_error {b : Gaussian} {T : Trace} (a : Allowed b) (h : T.Valid b) :
    ‖proxy T - Complex.exp (-(point b))‖ ≤ 1/10^14 := by
  have E := ray_error a (j := 200) (by decide)
  rw [damp,show tick 200 = 1 by norm_num [tick], Complex.ofReal_one,mul_one] at E
  have p := Gaussian.unit_pos
  have r : 0 < (Gaussian.unit:ℝ) := by exact_mod_cast p
  have d : (Gaussian.unit:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [proxy,h.2.2.2.2.2.2,div_sub' d,norm_div,Complex.norm_natCast,div_le_iff₀ r]
  apply E.trans
  norm_num [Gaussian.unit]

theorem center_num {s : ℂ} (h : s ≠ 0) :
    center s * s = numerator s (Complex.exp (-s)) := by
  rw [center,main,numerator,mul_assoc,add_mul,div_mul_cancel₀ _ h,mul_add,mul_sub,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  ring

theorem small_center {s z : ℂ} (a : 0 ≤ s.re) (u : 1 ≤ ‖s‖) (v : ‖s‖ ≤ 200)
    (e : ‖z - Complex.exp (-s)‖ ≤ 1/10^14)
    (n : ‖numerator s z‖ ≤ 1/10^7) : ‖center s‖ ≤ 1/10^6 := by
  have h : s ≠ 0 := norm_pos_iff.mp (by linarith only [u])
  have k : ‖Complex.exp (-s)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.neg_re,exp_le_one_iff]
    exact neg_nonpos.mpr a
  have z' : ‖z‖ ≤ 2 := by linarith only [k,e,norm_le_norm_sub_add z (Complex.exp (-s))]
  have y : ‖0.43677664*s - z - Complex.exp (-s)‖ ≤ 203 := by
    have d : ‖(0.43677664:ℂ)‖ ≤ 1 := by
      rw [show (0.43677664:ℂ) = ((0.43677664:ℝ):ℂ) by norm_num,
        Complex.norm_real,Real.norm_eq_abs]
      norm_num
    have w : ‖0.43677664*s‖ ≤ 200 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) d).trans v
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add w z')) k).trans (by norm_num))
  apply (le_mul_of_one_le_right (norm_nonneg (center s)) u).trans
  rw [← norm_mul,center_num h]
  have id : numerator s (Complex.exp (-s)) = numerator s z -
      (z-Complex.exp (-s))*(0.43677664*s-z-Complex.exp (-s)) := by
    unfold numerator; ring
  rw [id]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add n (mul_le_mul e y (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem radius_upper {s : ℂ} {l h R : ℝ} (a : 0 ≤ s.re) (t : freq < s.im)
    (p : l ≤ exp (-s.re)) (q : exp (-s.re) ≤ h) (g : (s.im / freq)^2 ≤ R) :
    radius s ≤ (h*R + (1-l)^2 / (2*1.2172)) * 0.002309383578 := by
  have e := exp_pos (-s.re)
  have f := freq_pos
  have b : 1 ≤ (s.im / freq)^2 :=
    one_le_pow₀ ((one_le_div f).mpr t.le)
  have z : 1 ≤ multiplier s := by
    rw [multiplier,ratio,ite_eq_right t.not_ge]
    exact le_add_of_le_of_nonneg b (div_nonneg (sub_nonneg.mpr (one_le_cosh _)) loss_den.le)
  have w : exp (-s.re)*(cosh s.re-1) = (1-exp (-s.re))^2/2 := by
    rw [cosh_eq,mul_sub,mul_div_assoc',mul_add,← exp_add,neg_add_cancel,exp_zero]
    ring
  have k : exp (-s.re) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr a)
  have v := pow_le_pow_left₀ (sub_nonneg.mpr k) (sub_le_sub_left p 1) 2
  have r : exp (-s.re)*multiplier s ≤ h*R + (1-l)^2/(2*1.2172) := by
    rw [multiplier,ratio,ite_eq_right t.not_ge,mul_add,← mul_div_assoc,w,div_div]
    apply add_le_add (mul_le_mul q g (sq_nonneg _) (e.le.trans q))
    exact div_le_div₀ (sq_nonneg _) v (by norm_num) (by linarith only [cosine.2])
  rw [radius,max_eq_right z,← mul_assoc]
  exact mul_le_mul r (by linarith only [bounds.1]) (by linarith only [bounds.2])
    ((mul_nonneg e.le (zero_le_one.trans z)).trans r)

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @small_center
#check @radius_upper
#print axioms proxy_error
#print axioms small_center
#print axioms radius_upper
