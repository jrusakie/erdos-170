module

public import Ruler170.FormAngle

/-!
# Fourier representation and positivity of the compact part

The same kernel is used for the finite entries, its complement and
its coupling. Interchange of integrations uses the first power of
the signal and integrability of the compact multiplier.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable {f : ℝ → ℝ} (a : Frame f)

include a

theorem band_formula : kernelB.operator.form f = ∫ t, band t * Spectral.power f t := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have E := a.signal.first
  have I : Integrable (Function.uncurry (fun (z : ℝ × ℝ) (t : ℝ) ↦
      f z.1 * f z.2 * (band t * cos (Spectral.scale t * (z.1-z.2))))) (μ.prod volume) := by
    have H : Integrable (fun z : (ℝ × ℝ) × ℝ ↦
        (f z.1.1*f z.1.2 * band z.2) * cos (Spectral.scale z.2*(z.1.1-z.1.2)))
        (μ.prod volume) :=
      ((E.mul_prod E).mul_prod band_int).mul_bdd (c := 1)
        (by unfold Spectral.scale; fun_prop)
        (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_cos_le_one _))
    simp only [mul_assoc] at H ⊢
    exact H
  refine (kernelB.formula a a.signal).trans ?_
  change (∫ z, f z.1 * f z.2 * ∫ t, band t * cos (Spectral.scale t * (z.1-z.2)) ∂volume ∂μ) = _
  simp only [← integral_const_mul]
  rw [integral_integral_swap I]
  apply integral_congr_ae
  filter_upwards with t
  rw [← spectrum a.signal t,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem energy :
    kernelB.operator.form f = frequency f - κ * Spectral.weight f := by
  rw [band_formula a,← a.signal.regular.total,frequency,← integral_const_mul,
    ← integral_sub (one_int a.signal) (a.signal.regular.power.const_mul κ)]
  apply integral_congr_ae
  filter_upwards with t
  rw [band]
  ring

omit a in
theorem positive : Positive kernelB.operator := by
  intro F h
  rw [band_formula h]
  exact integral_nonneg fun t ↦ mul_nonneg (band_nonneg _) (sq_nonneg _)

end Ruler170.Forms
#print axioms Ruler170.Forms.energy
#print axioms Ruler170.Forms.positive
