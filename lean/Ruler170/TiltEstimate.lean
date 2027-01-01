module

public import Ruler170.Spectrum

/-! # The loss from the tilted kernel, including variance zero -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Borel Windows Reduction Ruler170.Dual

variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]

theorem tilt_comparison (ha : 0 < initial μ) (hc : variance μ ≤ 0.0000163)
    {q : ℝ} (m : σ.real univ = q) :
    level σ - loss (variance μ) σ - (1600/399)*variance μ*q ≤ shifted μ σ := by
  have n : 0 ≤ q := m ▸ measureReal_nonneg
  have h := kernel_support μ
  have i : Integrable (fun z ↦ z^2) (kernel μ) := by
    refine Integrable.mono' (integrable_const 1) (by fun_prop) ?_
    filter_upwards [h] with z p
    have H : |z| ≤ 1 := abs_le.mpr ⟨by linarith only [p.1],by linarith only [p.2]⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg z) H 2
  have j : Integrable (fun z ↦ cosh (2*z)*wave σ z) (kernel μ) := by
    refine Integrable.mono' (integrable_const (cosh 1*q))
      ((by fun_prop : Measurable (fun z ↦ cosh (2*z))).mul (wave_good σ).meas).aestronglyMeasurable ?_
    filter_upwards [h] with z p
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (cosh_pos _)]
    have b : |2*z| ≤ 1 := abs_le.mpr ⟨by linarith only [p.1],by linarith only [p.2]⟩
    exact mul_le_mul (cosh_le_cosh.mpr (by rwa [abs_one])) ((wave_bound _ _).trans_eq m)
      (abs_nonneg _) (cosh_pos _).le
  have E : (∫ z, wave σ z - ((800/399)*q)*z^2 ∂kernel μ) ≤ shifted μ σ := by
    refine integral_mono_ae (((wave_good σ).integrable _).sub (i.const_mul _)) j ?_
    filter_upwards [h] with z p
    change wave σ z - 800 / 399*q*z^2 ≤ cosh (2*z)*wave σ z
    have B := (abs_le.mp ((wave_bound σ z).trans_eq m)).1
    linarith only [mul_le_mul_of_nonneg_left B (sub_nonneg.mpr (one_le_cosh (2*z))),
      mul_le_mul_of_nonneg_right (tilt_cost p) n]
  rw [integral_sub ((wave_good σ).integrable _) (i.const_mul _),
    integral_const_mul,kernel_moment ha] at E
  linarith only [E,mean_floor ha hc σ]

def floorLoss (v : ℝ) : ℝ := if v = 0 then 0 else 0.000042

theorem floor_cost (ha : 0 < initial μ) (hh : initial μ ≤ 0.630288)
    (hc : variance μ ≤ 0.0000163) {q : ℝ} (m : σ.real univ = q) :
    initial μ*level σ - initial μ*loss (variance μ) σ - floorLoss (variance μ)*q ≤
      initial μ*shifted μ σ := by
  have P : initial μ*(1600/399)*variance μ ≤ floorLoss (variance μ) := by
    unfold floorLoss
    split_ifs with h
    · simp [h]
    linarith only [hc,mul_le_mul_of_nonneg_right hh (variance_nonneg μ)]
  have n : 0 ≤ q := m ▸ measureReal_nonneg
  linarith only [mul_le_mul_of_nonneg_right P n,
    mul_le_mul_of_nonneg_left (tilt_comparison ha hc m) ha.le]

theorem loss_zero (σ : Measure ℝ) : loss 0 σ = 0 := by
  simp [loss,deficit,flat,base,span,min_eq_left (half_pos pi_pos).le]

end Ruler170.Spectral
#print axioms Ruler170.Spectral.floor_cost
