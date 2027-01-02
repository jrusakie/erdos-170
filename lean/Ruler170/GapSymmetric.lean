module

public import Ruler170.GapFormula

/-! Una desigualdad de diferencias simétricas y el primer momento absoluto de una ley. -/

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

theorem symmetric {μ : Measure ℝ} [IsFiniteMeasure μ] (a : μ.map Neg.neg = μ)
    {f g : ℝ → ℝ} (h : Good f) (i : Integrable g μ)
    (e : ∀ᵐ z ∂μ, g z ≤ f z + f (-z)) : (∫ z, g z ∂μ) ≤ 2 * ∫ z, f z ∂μ := by
  have E := integral_map (μ := μ) measurable_neg.aemeasurable h.meas.aestronglyMeasurable
  rw [a] at E
  have j : Integrable (fun z ↦ f (-z)) μ := (h.comp measurable_neg).integrable _
  have q : (∫ z, g z ∂μ) ≤ ∫ z, f z + f (-z) ∂μ := integral_mono_ae i ((h.integrable μ).add j) e
  rw [integral_add (h.integrable μ) j,← E,← two_mul] at q
  exact q

theorem abs_average {μ : Measure ℝ} [IsFiniteMeasure μ] (m : μ.real univ = 1)
    (i : Integrable (fun z : ℝ ↦ z^2) μ) (j : Integrable (fun z : ℝ ↦ |z|) μ) :
    (∫ z, |z| ∂μ) ≤ √(∫ z, z^2 ∂μ) := by
  let c := ∫ z, |z| ∂μ
  have e : (∫ z, (2*c)*|z| ∂μ) ≤ ∫ z, z^2 + c^2 ∂μ := by
    refine integral_mono (j.const_mul _) (i.add (integrable_const _)) fun z ↦ ?_
    have q := sq_nonneg (|z|-c)
    rw [sub_sq,sq_abs] at q
    change 2*c*|z| ≤ z^2+c^2
    linarith only [q]
  rw [integral_const_mul,integral_add i (integrable_const _),
    integral_const,smul_eq_mul,m,one_mul] at e
  apply Real.le_sqrt_of_sq_le
  unfold c at e
  linarith only [e]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem law_int {f : ℝ → ℝ} (e : Continuous f) : Integrable f u.law := by
  have j := e.integrableOn_Icc (μ := u.law) (a := -(1/20)) (b := 1/20)
  have l : ∀ᵐ z ∂u.law, z ∈ Icc (-(1/20:ℝ)) (1/20) :=
    d.support.mono fun _ h ↦ Ioo_subset_Icc_self h
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem l] at j

theorem law_abs : (∫ z, |z| ∂u.law) ≤ √(2*u.V) := by
  rw [← d.moment]
  exact abs_average d.mass (law_int d (by fun_prop)) (law_int d (by fun_prop))

theorem law_pos : 0 ≤ u.V := by
  linarith only [d.moment,integral_nonneg (μ := u.law) (fun z : ℝ ↦ sq_nonneg z)]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.symmetric
#check @Gap.abs_average
#check @Gap.law_int
#check @Gap.law_abs
#check @Gap.law_pos
#print axioms Gap.symmetric
#print axioms Gap.abs_average
#print axioms Gap.law_int
#print axioms Gap.law_abs
#print axioms Gap.law_pos
