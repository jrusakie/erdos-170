module

public import Ruler170.LaplaceSeparate

/-!
# An affine envelope for the sum of the two weights

At the critical frequency the expected cosine is small. A quadratic
minorant at π/2 converts this fact into an integral bound for the
absolute deviation from a chosen constant, including both endpoints.
-/

@[expose] public section
open Real Set
noncomputable section
namespace Ruler170.Harmonic.Laplace

theorem cosine_parabola (u : ℝ) : π^2/4 ≤ u^2 + π*cos u := by
  suffices ∀ x : ℝ, 0 ≤ x → π^2/4 ≤ x^2 + π*cos x by
    simpa only [sq_abs,cos_abs] using this |u| (abs_nonneg _)
  intro x hx
  rcases le_total (π/2) x with p|p
  · have g := abs_cos_sub_cos_le x (π/2)
    rw [cos_pi_div_two,sub_zero,abs_of_nonneg (sub_nonneg.mpr p),abs_le] at g
    linarith only [mul_le_mul_of_nonneg_left g.1 pi_pos.le,sq_nonneg (x-π/2)]
  have l := sin_ge_sub_cube (sub_nonneg.mpr p)
  rw [sin_pi_div_two_sub] at l
  have b : π*(π/2-x) ≤ 6 := by
    have r := mul_le_mul_of_nonneg_left (show π/2-x ≤ π/2 by linarith only [hx]) pi_pos.le
    linarith only [r,pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2]
  linarith only [mul_le_mul_of_nonneg_left l pi_pos.le,
    mul_le_mul_of_nonneg_right b (sq_nonneg (π/2-x))]

theorem parabola_bound (x : ℝ) : 2.46739 - 3.1416*cos x ≤ x^2 := by
  have e := mul_le_mul_of_nonneg_left (neg_one_le_cos x)
    (show 0 ≤ 3.1416-π by linarith only [pi_lt_d6])
  linarith only [e,cosine_parabola x,pi_gt_d6,pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2]

private theorem hyper_sq (x : ℝ) : 1 + x^2/2 ≤ cosh x := by
  have g : |x/2| ≤ |sinh (x/2)| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.mpr (abs_nonneg _)
  have e := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs,sq_abs] at e
  have r := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_sq] at r
  linarith only [e,r]

theorem hyper_line (x k : ℝ) : 1-k^2/32 + (1/2+k/16)*x^2 ≤ cosh x := by
  have g := pow_le_pow_left₀ (by positivity) (hyper_sq (x/2)) 2
  have r := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at r
  linarith only [g,r,cosh_sq (x/2),sq_nonneg (x^2-k)]

def shell (a x : ℝ) := exp (-a*x) + exp (-a*(1-x))

theorem shell_eq (a x : ℝ) :
    shell a x = 2*exp (-a/2)*cosh (a*(x-1/2)) := by
  rw [cosh_eq,shell,show -a*x = -a/2 + -(a*(x-1/2)) by ring,
    show -a*(1-x) = -a/2 + a*(x-1/2) by ring,exp_add,exp_add]
  ring

theorem shell_upper (a : ℝ) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    shell a x ≤ 1 + exp (-a) := by
  rw [show 1 + exp (-a) = shell a 0 by simp [shell],shell_eq,shell_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cosh_le_cosh,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [zero_sub,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem critical_floor {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    -0.626 ≤ c freq x := by
  have r := cos_two_mul (freq/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at r
  have l : -0.626 ≤ cos (freq/2) := by
    by_contra! p
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.626)
      (show 0.626 ≤ -cos (freq/2) by linarith only [p]) 2
    linarith only [cosine.2,r,e]
  unfold c
  rw [← cos_abs (freq*(x-1/2))]
  apply l.trans
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [band.2.1])
  rw [abs_mul,abs_of_nonneg freq_pos.le,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ freq_pos.le
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#print axioms cosine_parabola
#print axioms parabola_bound
#print axioms hyper_line
#print axioms shell_upper
#print axioms critical_floor
