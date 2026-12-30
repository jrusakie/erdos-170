module

public import Ruler170.GapLongHeight

/-! Se traslada la parte positiva del integrando de H antes de sumar los dos precios. -/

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

open Stationary Stationary.Solution Enclose

theorem upper_symmetric {μ : Measure ℝ} [IsFiniteMeasure μ] (a : μ.map Neg.neg = μ)
    {f g : ℝ → ℝ} (h : Good f) (i : Integrable g μ)
    (e : ∀ᵐ z ∂μ, f z + f (-z) ≤ 2*g z) :
    (∫ z, f z ∂μ) ≤ ∫ z, g z ∂μ := by
  have E := integral_map (μ := μ) measurable_neg.aemeasurable h.meas.aestronglyMeasurable
  rw [a] at E
  have j : Integrable (fun z ↦ f (-z)) μ := (h.comp measurable_neg).integrable _
  have q : (∫ z, f z + f (-z) ∂μ) ≤ ∫ z, 2*g z ∂μ :=
    integral_mono_ae ((h.integrable μ).add j) (i.const_mul _) e
  rw [integral_add (h.integrable μ) j,← E,integral_const_mul] at q
  linarith only [q]

theorem good_max (f : Test) (x : ℝ) : Good fun z ↦ max (f.val (x-z)) 0 := by
  have h : Good fun z ↦ f.val (x-z) := (Borel.good f).comp (measurable_const.sub measurable_id)
  obtain ⟨c,q⟩ := h.bdd
  refine ⟨h.meas.max measurable_const,c,fun z ↦ ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (q z)) ((abs_nonneg _).trans (q z))

theorem positive_mean (f : Test) (k : Tilt) (x : ℝ) :
    (mean k.H f).val x ≤ 1.3 * ∫ z, max (f.val (x-z)) 0 ∂k.K := by
  have a := good_max f x
  have e := integral_mono_measure k.dom
    (ae_of_all _ (fun z ↦ le_max_right (f.val (x-z)) (0:ℝ)))
    (a.integrable k.K).smul_measure_nnreal
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at e
  rw [mean_apply]
  exact (integral_mono (mean_int _ _ _) (a.integrable k.H) (fun _ ↦ le_max_left _ _)).trans e

theorem charge_good (u : Front) (x y : ℝ) : Good fun s ↦ chargeAt u (x-s) (y-s) := by
  have a : Good fun s ↦ u.W.val (y-s) :=
    (Borel.good _).comp (measurable_const.sub measurable_id)
  have b : Good fun s ↦ u.Y.val (x-s) :=
    (Borel.good _).comp (measurable_const.sub measurable_id)
  exact (a.sub (b.smul u.β)).add ((good_max (acting u.b u.shape) x).smul 1.3)

theorem charge_mean (u : Front) (k : Tilt) (x y : ℝ) :
    (u.U k).val y + (u.loss k).val x ≤ ∫ s, chargeAt u (x-s) (y-s) ∂k.K := by
  have a := mean_int k.K u.W y
  have b := (mean_int k.K u.Y x).const_mul u.β
  have c := ((good_max (acting u.b u.shape) x).integrable k.K).const_mul 1.3
  have h := positive_mean (acting u.b u.shape) k x
  rw [Front.U,Front.loss,sub_val,scale_val,Front.Z,Front.low,mean_apply k.K,mean_apply k.K]
  have g : Integrable (fun s ↦ u.W.val (y-s) - u.β*u.Y.val (x-s)) k.K := a.sub b
  unfold chargeAt
  rw [integral_add g c,integral_sub a b,integral_const_mul,integral_const_mul]
  linarith only [h]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.upper_symmetric
#check @Gap.positive_mean
#check @Gap.charge_mean
#print axioms Gap.upper_symmetric
#print axioms Gap.positive_mean
#print axioms Gap.charge_mean
