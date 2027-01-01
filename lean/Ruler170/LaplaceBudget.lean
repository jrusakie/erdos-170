module

public import Ruler170.LaplaceLoss

/-!
# Disks for the product of two damped endpoint transforms

There is no hypothesis on the location or number of complex zeroes.
Both the deviation of the excess mass from the cutoff and its weighted
loss are charged to the same budget.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers

def center (s : ℂ) := Complex.exp (-s) * (main s + 0.43677664)
def radius (s : ℂ) := exp (-s.re) * (max 1 (multiplier s) * (2.43677664-leech))

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℂ}
    (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (ha : 0 ≤ s.re) (hb : 0 < s.im)

include hf ha hb in
theorem deviation :
    ‖(∫ t, wave s t ∂fold μ) - ((fold μ).real univ : ℂ)‖ ≤
      multiplier s * ∫ t, loss freq t ∂fold μ := by
  have w : (∫ _t : ℝ, (1:ℂ) ∂fold μ) = ((fold μ).real univ : ℂ) := by
    rw [integral_const,Complex.real_smul,mul_one]
  rw [← w, ← integral_sub (wave_integrable hf s) (integrable_const _),
    ← integral_const_mul]
  apply le_trans (norm_integral_le_integral_norm _)
  apply integral_mono_ae ((wave_integrable hf s).sub (integrable_const _)).norm
    (((good_loss freq).integrable _).const_mul _)
  filter_upwards [supported hf] with x hx
  exact wave_loss ha hb hx

include hf hc ha hb

theorem product_disk :
    ‖P μ s * Q μ s - center s‖ ≤ radius s := by
  have hs : s ≠ 0 := by intro h; rw [h,Complex.zero_im] at hb; exact lt_irrefl _ hb
  have k : (fold μ).real univ ≤ 0.43677664 := (mass_bounds hf hc).2.2.2.1
  have step : ‖((fold μ).real univ : ℂ) - 0.43677664‖ = 0.43677664 - (fold μ).real univ := by
    rw [show (0.43677664:ℂ) = ((0.43677664:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr k)]
    ring
  have r := pays hf
  let D := max 1 (multiplier s)
  have e : 1 ≤ D := le_max_left _ _
  have g : multiplier s ≤ D := le_max_right _ _
  rw [exact_product hf hs,center,← mul_sub,add_sub_add_left_eq_sub,norm_mul,Complex.norm_exp,
    Complex.neg_re,radius]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← dist_eq_norm]
  apply (dist_triangle _ (((fold μ).real univ):ℂ) _).trans
  rw [dist_eq_norm,dist_eq_norm,step]
  calc
    _ ≤ D * ((∫ t, loss freq t ∂fold μ) + (0.43677664-(fold μ).real univ)) := by
      rw [mul_add]
      exact add_le_add ((deviation hf ha hb).trans (mul_le_mul_of_nonneg_right g r.1))
        (le_mul_of_one_le_left (sub_nonneg.mpr k) e)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [r.2,total hf])
      (zero_le_one.trans e)

theorem product_small :
    ‖P μ s‖ * ‖Q μ s‖ ≤ ‖center s‖ + radius s := by
  rw [← norm_mul,add_comm]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add_left (product_disk hf hc ha hb) _)

theorem right_small {l : ℝ} (p : 0 < l) (q : l ≤ ‖P μ s‖) :
    ‖Q μ s‖ ≤ (‖center s‖ + radius s) / l := by
  rw [le_div_iff₀ p,mul_comm]
  exact (mul_le_mul_of_nonneg_right q (norm_nonneg _)).trans (product_small hf hc ha hb)

theorem anchored {z : ℂ} {d l : ℝ} (p : 0 < l) (q : l ≤ ‖P μ s‖)
    (u : ‖z - P μ s‖ ≤ d) :
    ‖z * Q μ s - Complex.exp (-s) * (main s + ∫ t, wave s t ∂fold μ)‖ ≤
      d * ((‖center s‖ + radius s) / l) := by
  have hs : s ≠ 0 := by intro h; rw [h,Complex.zero_im] at hb; exact lt_irrefl _ hb
  rw [← exact_product hf hs,← sub_mul,norm_mul]
  exact mul_le_mul u (right_small hf hc ha hb p q) (norm_nonneg _) ((norm_nonneg _).trans u)

end Ruler170.Harmonic.Laplace

open Ruler170.Harmonic.Laplace
#check @product_disk
#check @anchored
#print axioms product_disk
#print axioms right_small
#print axioms anchored
