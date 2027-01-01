module

public import Ruler170.TiltEstimate
public import Ruler170.Clipping

/-!
# Removing the unknown density from the quadratic form

The pair kernel is used on the absolute value of the autocorrelation.
This is no larger than using the autocorrelation of the absolute value.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Borel Windows Reduction Ruler170.Dual

def damp (σ : Measure ℝ) (x : ℝ) := exp (-2*x)*wave σ x
def pair (b : ℝ) (σ : Measure ℝ) := ∫ x, damp σ x ∂Split.base b
def charge (b : ℝ) (σ : Measure ℝ) := ∫ x, |damp σ x| ∂Split.base b
def actual (μ : Measure ℝ) (b : ℝ) (σ : Measure ℝ) :=
  ∫ x, Split.density μ b x * damp σ x ∂Split.base b

def radius : ℝ := 0.1509

variable {μ σ : Measure ℝ} [IsFiniteMeasure σ] {b q : ℝ}

theorem damp_int (b : ℝ) (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Integrable (damp σ) (Split.base b) := by
  refine Integrable.mono' (integrable_const (exp (-2*b)*σ.real univ))
    ((by fun_prop : Measurable (fun x : ℝ ↦ exp (-2*x))).mul (wave_good σ).meas).aestronglyMeasurable ?_
  have h : ∀ᵐ x ∂Split.base b, x ∈ Icc b 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [h] with x p
  rw [Real.norm_eq_abs,damp,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr (by linarith only [p.1])) (wave_bound _ _)
    (abs_nonneg _) (exp_pos _).le

theorem pair_le : pair b σ ≤ charge b σ :=
  integral_mono (damp_int b σ) (damp_int b σ).abs (fun _ ↦ le_abs_self _)

theorem density_bound (ha : 0 < initial μ) (hc : charge b σ ≤ radius*q) :
    (pair b σ - radius*q)/(2*initial μ) ≤ actual μ b σ := by
  have E := damp_int b σ
  have I : Integrable (fun x ↦ Split.density μ b x * damp σ x) (Split.base b) := by
    have d := Split.bounded ha b
    refine Integrable.mono' (E.abs.const_mul (1/initial μ)) (d.1.mul
      ((by fun_prop : Measurable (fun x : ℝ ↦ exp (-2*x))).mul (wave_good σ).meas)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Split.limits ha b x).1]
    exact mul_le_mul_of_nonneg_right (Split.limits ha b x).2 (abs_nonneg _)
  apply (div_le_iff₀ (by positivity : 0 < 2*initial μ)).mpr
  refine (sub_le_sub_left hc _).trans ?_
  rw [pair,charge,actual,← integral_sub E E.abs,← integral_mul_const]
  refine integral_mono (E.sub E.abs) (I.mul_const _) ?_
  intro x
  change damp σ x-|damp σ x| ≤ Split.density μ b x * damp σ x * (2*initial μ)
  obtain ⟨l,r⟩ := Split.limits ha b x
  rcases le_total 0 (damp σ x) with t|t
  · rw [abs_of_nonneg t,sub_self]
    positivity
  rw [abs_of_nonpos t]
  linarith only [mul_le_mul_of_nonpos_right ((le_div_iff₀ ha).mp r) t]

end Ruler170.Spectral
#print axioms Ruler170.Spectral.density_bound
