module

public import Ruler170.AffineWindowsTest

/-!
# Normalisation of the initial interval

The difference law is the autocorrelation of a probability on the
half-open interval. No mass from the remaining interval is retained.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Reduction MeasureTheory.Measure

def probability (μ : Measure ℝ) :=
  (1 / initial μ).toNNReal • μ.restrict (Ico 0 (1/20))

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

instance : IsFiniteMeasure (probability μ) := by unfold probability; infer_instance

omit [IsFiniteMeasure μ] in
theorem normalized (h : 0 < initial μ) : (probability μ).real univ = 1 := by
  rw [probability,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (by positivity),
    measureReal_def,restrict_apply MeasurableSet.univ,univ_inter]
  change 1 / initial μ * initial μ = 1
  exact div_mul_cancel₀ _ h.ne'

omit [IsFiniteMeasure μ] in
theorem confined : ∀ᵐ x ∂probability μ, x ∈ Ico (0:ℝ) (1/20) := by
  unfold probability
  exact ae_smul_measure (ae_restrict_mem measurableSet_Ico) _

theorem normalized_law (h : 0 < initial μ) :
    Dual.correlation (probability μ) = Dual.kernel μ := by
  rw [Dual.kernel,Dual.correlation,Dual.correlation,probability,prod_smul_left,
    prod_smul_right,smul_smul,Measure.map_smul _ (by fun_prop)]
  have E : (1 / initial μ).toNNReal * (1 / initial μ).toNNReal =
      (1 / initial μ ^ 2).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity)]
    ring
  rw [E]

end Ruler170.Affine
#print axioms Ruler170.Affine.normalized_law
