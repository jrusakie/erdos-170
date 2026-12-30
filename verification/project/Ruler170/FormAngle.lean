module

public import Ruler170.FormMultiplier

/-!
# Dual cosine identity with the original frequency scale
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

open FourierTransform

variable {f : ℝ → ℝ} (a : Signal f) (t : ℝ)

def cosPart (f : ℝ → ℝ) (t x : ℝ) := f x * cos (Spectral.scale t * x)
def sinPart (f : ℝ → ℝ) (t x : ℝ) := f x * sin (Spectral.scale t * x)

include a

theorem cosine :
    (𝓕 (promoted f) t).re = ∫ x, cosPart f t x := by
  rw [transform_eq]
  refine (integral_re (a.phase_int t)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change (phase (Spectral.scale t) x * (f x:ℂ)).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase,Complex.exp_ofReal_mul_I_re,
    cos_neg,cosPart]
  ring

theorem sine :
    (𝓕 (promoted f) t).im = -(∫ x, sinPart f t x) := by
  rw [transform_eq,← integral_neg]
  refine (integral_im (a.phase_int t)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change (phase (Spectral.scale t) x * (f x:ℂ)).im = _
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,phase,Complex.exp_ofReal_mul_I_im,
    sin_neg,sinPart]
  ring

theorem spectrum :
    (∫ z : ℝ × ℝ, f z.1 * f z.2 * cos (Spectral.scale t * (z.1-z.2))
      ∂volume.prod volume) = Spectral.power f t := by
  have P : Integrable (cosPart f t) :=
    a.first.mul_bdd (c := 1) (by fun_prop)
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_cos_le_one _))
  have N : Integrable (sinPart f t) :=
    a.first.mul_bdd (c := 1) (by fun_prop)
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_sin_le_one _))
  rw [Spectral.power,Complex.sq_norm,Complex.normSq_apply,cosine a,sine a,
    neg_mul_neg,← integral_prod_mul (cosPart f t) (cosPart f t),
    ← integral_prod_mul (sinPart f t) (sinPart f t),← integral_add (P.mul_prod P) (N.mul_prod N)]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_sub,cos_sub]
  simp only [cosPart,sinPart]
  ring

end Ruler170.Forms
#print axioms Ruler170.Forms.spectrum
