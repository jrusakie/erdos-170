module

public import Ruler170.LaplacePair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One budget for the two components of a complex moment

The modulus of cosh z − 1 has an exact real expression. The real and
imaginary arguments can therefore be compared with the same loss.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Harmonic.Laplace

theorem norm_cosh_sub_one (z : ℂ) :
    ‖Complex.cosh z - 1‖ = cosh z.re - cos z.im := by
  have E : Complex.cosh z - 1 = (Complex.exp z - 1)^2 / (2 * Complex.exp z) := by
    have h := Complex.exp_ne_zero z
    rw [Complex.cosh,Complex.exp_neg]
    field_simp
    ring
  have d (w : ℂ) : ‖w-1‖^2 = ‖w‖^2-2*w.re+1 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  rw [E,norm_div,norm_pow,d,norm_mul,Complex.norm_exp,Complex.exp_re,cosh_eq,exp_neg]
  norm_num
  have p := exp_pos z.re
  field_simp
  ring

private theorem sinh_convex : ConvexOn ℝ (Ici 0) sinh := by
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
  · exact fun x _ ↦ (hasDerivAt_sinh x).differentiableAt.differentiableWithinAt
  · rw [Real.deriv_sinh]
    exact fun x _ ↦ (hasDerivAt_cosh x).differentiableAt.differentiableWithinAt
  intro x hx
  change deriv (deriv _) x ≥ _
  rw [Real.deriv_sinh,Real.deriv_cosh]
  exact sinh_nonneg_iff.mpr hx

private theorem hyper_shift (t : ℝ) : cosh t - 1 = 2*sinh (t/2)^2 := by
  have e := cosh_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_sq] at e
  linarith only [e]

theorem hyper_loss {a x : ℝ} (p : 0 ≤ a) (h : x ∈ Icc (0:ℝ) 1) :
    cosh (a*x) - 1 ≤ x^2 * (cosh a - 1) := by
  have am : a/2 ∈ Ici (0:ℝ) := by exact div_nonneg p (by norm_num)
  have f := sinh_convex.2 (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) am (sub_nonneg.mpr h.2) h.1
    (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,sinh_zero] at f
  rw [hyper_shift,hyper_shift,show a*x/2 = x*(a/2) by ring]
  have k := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (mul_nonneg h.1 am)) f 2
  rw [mul_pow] at k
  linarith only [k]

theorem loss_floor {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    x^2 * (1 - cos freq) ≤ loss freq x := by
  have p := freq_pos
  have q : freq / 2 ≤ π := by linarith only [band.2.1]
  have a : 0 ≤ freq*x/2 := div_nonneg (mul_nonneg p.le h.1) (by norm_num)
  have b : freq*x/2 ≤ freq/2 := by gcongr; exact mul_le_of_le_one_right p.le h.2
  have c := chord a b q
  have d : x * sin (freq/2) ≤ sin (freq*x/2) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < freq/2 by positivity)
    linarith only [c]
  have r := pow_le_pow_left₀ (mul_nonneg h.1 (sin_nonneg_of_nonneg_of_le_pi
    (a.trans b) q)) d 2
  rw [mul_pow] at r
  rw [loss,score,shift,shift]
  linarith only [r]

def multiplier (s : ℂ) := ratio s.im + (cosh s.re - 1) / (1 - cos freq)

theorem loss_den : 0 < 1 - cos freq := by
  have b := cos_nonpos_of_pi_div_two_le_of_le (x := freq)
    (by unfold freq; linarith only [pi_lt_d6]) (by unfold freq; linarith only [pi_gt_d6])
  linarith only [b]

theorem wave_loss {s : ℂ} (ha : 0 ≤ s.re) (hb : 0 < s.im) {x : ℝ}
    (h : x ∈ Icc (0:ℝ) 1) : ‖wave s x - 1‖ ≤ multiplier s * loss freq x := by
  rw [wave,norm_cosh_sub_one,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_zero,zero_add,multiplier,add_mul]
  have l := ratio_bound hb h
  have u := hyper_loss ha h
  have v : (x^2) * (cosh s.re - 1) ≤ (cosh s.re - 1) / (1 - cos freq) * loss freq x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ loss_den]
    linarith only [mul_le_mul_of_nonneg_left (loss_floor h) (sub_nonneg.mpr (one_le_cosh s.re))]
  unfold loss score at *
  linarith only [l,u,v]

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @wave_loss
#print axioms norm_cosh_sub_one
#print axioms hyper_loss
#print axioms loss_floor
#print axioms wave_loss
