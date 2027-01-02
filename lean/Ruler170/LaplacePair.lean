module

public import Ruler170.TreeEndpointStrip

/-!
# A pair of damped transforms

Both transforms use the same complex parameter. Their product sees
the folded excess through cosh, including its whole atom at zero.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Dual

def P (μ : Measure ℝ) (s : ℂ) := ∫ x, Complex.exp (-s * x) ∂μ
def Q (μ : Measure ℝ) (s : ℂ) := ∫ x, Complex.exp (-s * (1-(x:ℂ))) ∂μ
def main (s : ℂ) := (Complex.exp s - Complex.exp (-s)) / s
def wave (s : ℂ) (t : ℝ) := Complex.cosh (s*t)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem on_segment {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (h : ∀ᵐ x ∂ν, x ∈ Icc a b) {f : ℝ → ℂ} (e : Continuous f) : Integrable f ν := by
  have t : IntegrableOn f (Icc a b) ν := e.continuousOn.integrableOn_compact isCompact_Icc
  rw [IntegrableOn,restrict_eq_self_of_ae_mem h] at t
  exact t

theorem product (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℂ) :
    P μ s * Q μ s = Complex.exp (-s) * ∫ t : ℝ, Complex.exp (s*t) ∂correlation μ := by
  rw [P,Q,← integral_prod_mul,correlation,integral_map (by fun_prop)
    (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (s*t)) _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Complex.exp_add,← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem over_interval {s : ℂ} (hs : s ≠ 0) :
    (∫ t in Icc (-1:ℝ) 1, Complex.exp (s*t)) = main s := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_exp_mul_complex hs]
  simp [main]

theorem wave_integrable (hf : Feasible μ) (s : ℂ) : Integrable (wave s) (fold μ) :=
  on_segment (supported hf) (by unfold wave; fun_prop)

theorem over_slack (hf : Feasible μ) (s : ℂ) :
    (∫ t : ℝ, Complex.exp (s*t) ∂slack μ) = ∫ t, wave s t ∂fold μ := by
  have e : (∫ t : ℝ, Complex.exp (s*(-t:ℝ)) ∂slack μ) =
      ∫ t : ℝ, Complex.exp (s*t) ∂slack μ := by
    conv => rhs; rw [← slack_even hf,integral_map measurable_neg.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (s*t)) _)]
  have symm (x : ℝ) : wave s |x| =
      (Complex.exp (s*x) + Complex.exp (s*(-x:ℝ)))/2 := by
    rw [wave,Complex.cosh,Complex.ofReal_neg,mul_neg]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,Complex.ofReal_neg,mul_neg,neg_neg,add_comm]
  rw [fold, integral_map (by fun_prop) (by unfold wave; fun_prop :
      AEStronglyMeasurable (wave s) _)]
  simp_rw [symm]
  rw [integral_div,integral_add
    (on_segment (slack_support hf) (by fun_prop))
    (on_segment (slack_support hf) (by fun_prop)),e]
  ring

theorem exact_product (hf : Feasible μ) {s : ℂ} (hs : s ≠ 0) :
    P μ s * Q μ s = Complex.exp (-s) * (main s + ∫ t, wave s t ∂fold μ) := by
  rw [product,← balance hf,integral_add_measure (on_segment (slack_support hf) (by fun_prop))
    (Continuous.integrableOn_Icc (by fun_prop)),over_interval hs,over_slack hf,add_comm]

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @Ruler170.Harmonic.Laplace.exact_product
#print axioms product
#print axioms over_slack
#print axioms Ruler170.Harmonic.Laplace.exact_product
