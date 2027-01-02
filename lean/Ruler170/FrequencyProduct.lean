module

public import Ruler170.Factorization

/-! # The angular frequency multiplier of each signed component -/

@[expose] public section
open Real MeasureTheory Measure Filter Set FourierTransform
noncomputable section

namespace Ruler170.Spectral

def phase (t x : ℝ) := Complex.exp (↑(-(t*x))*Complex.I)
def transform (μ : Measure ℝ) (t : ℝ) := ∫ x, phase t x ∂μ
def Factor.multiplier (m : Factor) (t : ℝ) := transform m.pos t - transform m.neg t
def gain (M : Factors) (t : ℝ) := ∑ i, ‖(M i).multiplier t‖^2

theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem transform_eq (f : ℝ → ℝ) (t : ℝ) :
    𝓕 (promoted f) t = ∫ x, phase (scale t) x * (f x:ℂ) := by
  rw [fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase,smul_eq_mul,scale,show -2*π*x*t = -(2*π*t*x) by ring]
  rfl

variable {f : ℝ → ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem Signal.phase_int (h : Signal f) (t : ℝ) :
    Integrable (fun x ↦ phase (scale t) x * (f x:ℂ)) :=
  h.first.ofReal.bdd_mul (c := 1) (by unfold phase; fun_prop)
    (ae_of_all _ fun x ↦ (phase_norm _ x).le)

theorem Signal.product_formula (h : Signal f) (t : ℝ) :
    𝓕 (promoted (spread μ f)) t = transform μ (scale t) * 𝓕 (promoted f) t := by
  have I : Integrable (Function.uncurry (fun x y ↦ phase (scale t) x * (f (x-y):ℂ)))
      (volume.prod μ) := by
    refine (h.join μ).ofReal.bdd_mul (c := 1) ?_ ?_
    · exact ((show Measurable (phase (scale t)) by unfold phase; fun_prop).comp
        measurable_fst).aestronglyMeasurable
    exact ae_of_all _ fun z ↦ (phase_norm _ _).le
  rw [transform_eq,transform,← integral_mul_const]
  simp only [spread,← integral_complex_ofReal,← integral_const_mul]
  rw [integral_integral_swap I]
  apply integral_congr_ae
  filter_upwards with y
  have H := (transform_eq (fun x ↦ f (x + -y)) t).symm.trans (shift_hat (promoted f) (-y) t)
  rw [show phase (scale t) y = angle t (-y) by
    unfold phase scale angle
    rw [mul_neg]]
  simpa only [sub_eq_add_neg,smul_eq_mul] using H

theorem Signal.multiply (h : Signal f) (m : Factor) (t : ℝ) :
    𝓕 (promoted (m.apply f)) t = m.multiplier (scale t) * 𝓕 (promoted f) t := by
  rw [Factor.multiplier,sub_mul,← h.product_formula m.pos,← h.product_formula m.neg]
  simp only [Factor.apply,transform_eq,Pi.sub_apply,Complex.ofReal_sub,mul_sub]
  rw [integral_sub ((h.smeared m.pos).phase_int t) ((h.smeared m.neg).phase_int t)]

theorem Signal.gain_eq (h : Signal f) (M : Factors) (t : ℝ) :
    strength (products M f) t = gain M (scale t) * power f t := by
  rw [strength,gain,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [products,power,h.multiply,norm_mul,mul_pow]
    rfl

end Ruler170.Spectral
#print axioms Ruler170.Spectral.Signal.gain_eq
