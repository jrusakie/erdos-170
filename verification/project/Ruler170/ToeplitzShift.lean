module

public import Ruler170.ToeplitzBand

/-!
# Phase modulation before the Fourier transform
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

def twist (a t : ℝ) := angle t a • (band t:ℂ)

theorem twist_norm (a t : ℝ) : ‖twist a t‖ = |band t| := by
  rw [twist,norm_smul,angle,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs]

theorem integrable (a : ℝ) : Integrable (twist a) :=
  band_int.abs.mono' (by unfold twist angle; have := band_cont; fun_prop)
    (ae_of_all _ fun t ↦ (twist_norm a t).le)

theorem square_int (a : ℝ) : MemLp (twist a) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (integrable a).aestronglyMeasurable).mpr
  simp only [twist_norm,sq_abs]
  exact signal.regular.second

theorem translate (a t : ℝ) : 𝓕 (twist a) t = (wave (t-a):ℂ) := by
  rw [← Fourier,fourier_real_eq_integral_exp_smul,fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [twist,angle,smul_smul,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem angle_shift (a b t : ℝ) : twist b t = angle t (b-a) • twist a t := by
  rw [twist,twist,angle,angle,angle,smul_smul,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem before (a b t : ℝ) :
    (⟪twist a t,twist b t⟫ : ℂ).re = band t^2 * cos (Spectral.scale t*(a-b)) := by
  rw [angle_shift a b,real_angle,twist_norm,sq_abs,Spectral.scale,← neg_sub a b,mul_neg,cos_neg]

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.translate
