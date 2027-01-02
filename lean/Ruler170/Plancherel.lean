module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Tactic

/-!
# On L¹ ∩ L² the two Fourier transforms agree almost everywhere

Test against smooth compactly supported functions. We use the
tempered-distribution interface of Mathlib for the L² transform and
Fubini for the integral. The normalization is exp(-2πi x ξ).
-/

@[expose] public section
open Real MeasureTheory SchwartzMap FourierTransform
open scoped ContDiff ComplexInnerProductSpace
noncomputable section

namespace Ruler170.Spectral

theorem continuous_hat {f : ℝ → ℂ} (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

theorem pairing_hat {f : ℝ → ℂ} (h : Integrable f) (g : 𝓢(ℝ,ℂ)) :
    (∫ x, (𝓕 g) x • f x) = ∫ y, g y • (𝓕 f) y := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable h)

theorem agree {f : ℝ → ℂ} (h : Integrable f) (m : MemLp f 2) :
    (⇑(𝓕 (m.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_hat h).locallyIntegrable
  intro g a b
  let G := (show HasCompactSupport (Complex.ofRealCLM ∘ g) from b.comp_left rfl).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have e := congrArg (fun T : 𝓢'(ℝ,ℂ) ↦ T G) (Lp.fourier_toTemperedDistribution_eq (m.toLp f))
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at e
  have E : (∫ x, G x • (𝓕 (m.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x) = ∫ y, G y • (𝓕 f) y := by
    rw [← pairing_hat h G, ← e]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx]
  simpa [G] using E

end Ruler170.Spectral
#print axioms Ruler170.Spectral.agree
