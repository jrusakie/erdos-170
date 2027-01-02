module

public import Ruler170.GapMeans

/-! Medio momento sobre la parte negativa, con un átomo permitido en cero. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

def negSquare (z : ℝ) := (min z 0)^2

theorem negSquare_nonneg (z : ℝ) : 0 ≤ negSquare z := sq_nonneg _

theorem negSquare_add (z : ℝ) : negSquare z + negSquare (-z) = z^2 := by
  unfold negSquare
  rcases le_total z 0 with l|l
  · rw [min_eq_left l,min_eq_right (neg_nonneg.mpr l)]
    ring
  rw [min_eq_right l,min_eq_left (neg_nonpos.mpr l)]
  ring

variable {μ : Measure ℝ}

theorem negSquare_int (i : Integrable (fun z : ℝ ↦ z^2) μ) : Integrable negSquare μ := by
  apply i.mono' (by unfold negSquare; fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (negSquare_nonneg _)]
  exact (le_add_of_nonneg_right (negSquare_nonneg (-z))).trans_eq (negSquare_add z)

theorem half (e : μ.map Neg.neg = μ) (i : Integrable (fun z : ℝ ↦ z^2) μ) :
    (∫ z, negSquare z ∂μ) = (∫ z, z^2 ∂μ)/2 := by
  have E := integral_map (μ := μ) measurable_neg.aemeasurable
    (f := negSquare) (by unfold negSquare; fun_prop)
  rw [e] at E
  have a : Integrable (fun z ↦ negSquare (-z)) μ := by
    refine i.mono' (by unfold negSquare; fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (negSquare_nonneg _)]
    exact (le_add_of_nonneg_left (negSquare_nonneg z)).trans_eq (negSquare_add z)
  have f : (∫ z, negSquare z + negSquare (-z) ∂μ) = ∫ z, z^2 ∂μ :=
    integral_congr_ae (ae_of_all _ negSquare_add)
  rw [integral_add (negSquare_int i) a,← E] at f
  linarith only [f]

def moment (k : Tilt) := ∫ z, z^2 ∂k.K

theorem moment_nonneg (k : Tilt) : 0 ≤ moment k := integral_nonneg fun _ ↦ sq_nonneg _

theorem pay_K {k : Tilt} {f : Test} {x M : ℝ}
    (cap : ∀ s ∈ Icc (-0.11:ℝ) 0.11, f.val (x-s) ≤ M*negSquare s) :
    (mean k.K f).val x ≤ M*(moment k/2) := by
  rw [mean_apply,moment,← half k.symm (square_int k),← integral_const_mul]
  exact integral_mono_ae (mean_int _ _ _) ((negSquare_int (square_int k)).const_mul _)
    (k.band.mono cap)

theorem pay_H {k : Tilt} {f : Test} {x M : ℝ} (n : 0 ≤ M)
    (cap : ∀ s ∈ Icc (-0.11:ℝ) 0.11, f.val (x-s) ≤ M*negSquare s) :
    (mean k.H f).val x ≤ 1.3*(M*(moment k/2)) := by
  have i := (negSquare_int (square_int k)).const_mul M
  have l := integral_mono_measure k.dom
    (ae_of_all _ (fun z ↦ mul_nonneg n (negSquare_nonneg z))) i.smul_measure_nnreal
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul,integral_const_mul (μ := k.K),
    half k.symm (square_int k)] at l
  rw [mean_apply]
  exact (integral_mono_ae (mean_int _ _ _) ((negSquare_int (h_integrable k (by fun_prop))).const_mul _)
    (k.support.mono cap)).trans l

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.half
#check @Gap.pay_K
#check @Gap.pay_H
#print axioms Gap.half
#print axioms Gap.pay_K
#print axioms Gap.pay_H
