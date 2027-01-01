module

public import Ruler170.GradientDistance

/-!
# The even real transform of the finite band

The scale function carries the cycles-to-radians conversion.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Spectral Ruler170.Shares
open FourierTransform
open scoped ComplexInnerProductSpace

namespace Band

def wave (x : ℝ) := ∫ u, band u * cos (Spectral.scale u*x)
def twin (x : ℝ) := ∫ u, band u^2 * cos (Spectral.scale u*x)

theorem signal : Signal band := by
  refine ⟨⟨band_cont.measurable,1,fun x ↦ ?_⟩,band_int⟩
  rw [abs_of_nonneg (band_nonneg _),band,flat,κ]
  exact (sub_le_self _ (sq_nonneg _)).trans (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one _) 2)

theorem flip (x : ℝ) : band (-x) = band x := by
  rw [band,band,flat,flat,span_eq,span_eq,abs_neg]

theorem real (x : ℝ) : (𝓕 (promoted band) x).re = wave x := by
  rw [cosine signal]
  apply integral_congr_ae
  filter_upwards with u
  rw [cosPart,Spectral.scale,Spectral.scale,show 2*π*x*u = 2*π*u*x by ring]

theorem imag (x : ℝ) : (𝓕 (promoted band) x).im = 0 := by
  rw [sine signal]
  have E := integral_neg_eq_self (sinPart band x) volume
  simp only [sinPart,flip,mul_neg,sin_neg,integral_neg] at E
  unfold sinPart
  linarith only [E]

theorem Fourier (x : ℝ) : 𝓕 (promoted band) x = (wave x:ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,real]
  rw [Complex.ofReal_im,imag]

theorem continuous : Continuous wave := by
  rw [show wave = fun x ↦ (𝓕 (promoted band) x).re from funext fun x ↦ (real x).symm]
  exact Complex.continuous_re.comp (continuous_hat band_int.ofReal)

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.Fourier
