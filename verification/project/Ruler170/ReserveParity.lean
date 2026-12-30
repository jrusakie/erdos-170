module

public import Ruler170.ReserveYDif

/-! Promediar las dos orientaciones contra probabilidades simétricas, sin suponer densidad. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact


open Gap

theorem flip_integ {μ : Measure ℝ} [IsFiniteMeasure μ] (a : μ.map Neg.neg = μ)
    {f : ℝ → ℝ} (h : Good f) : (∫ z, f (-z) ∂μ) = ∫ z, f z ∂μ := by
  have E := integral_map (μ := μ) measurable_neg.aemeasurable h.meas.aestronglyMeasurable
  rw [a] at E
  exact E.symm

theorem compress {μ : Measure ℝ} [IsFiniteMeasure μ] (a : μ.map Neg.neg = μ)
    (m : μ.real univ = 1) {f g : ℝ → ℝ} (h : Good f) (i : Integrable g μ)
    (c : ℝ) (e : ∀ᵐ z ∂μ, |f z + f (-z) - 2*c| ≤ g z) :
    2 * |(∫ z, f z ∂μ) - c| ≤ ∫ z, g z ∂μ := by
  have b := h.integrable μ
  have j : Integrable (fun z ↦ f (-z)) μ := (h.comp measurable_neg).integrable _
  have E : ‖∫ z, f z+f (-z)-2*c ∂μ‖ ≤ ∫ z, g z ∂μ :=
    norm_integral_le_of_norm_le i (e.mono (fun _ hz ↦ by rwa [norm_eq_abs]))
  rw [norm_eq_abs,integral_sub (show Integrable (fun z ↦ f z + f (-z)) μ from b.add j)
    (integrable_const _),integral_add b j,flip_integ a h,integral_const,m,one_smul,
    ← two_mul,← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at E
  exact E

theorem slice_base (r : X) (f : Test) : (Borel.slice r f).val 0 = read f r := by
  rw [← left_read,shift_zero]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem centered_mean {s : ℝ} (q : |s| ≤ 0.11) :
    |(Borel.slice u.P u.loA).val s| ≤ 1272*u.V := by
  let f := Borel.slice u.P u.Z₁
  have H : Good (fun z ↦ f.val (z+s)) := (Borel.good f).comp (measurable_id.add measurable_const)
  have E := compress d.even d.mass H
    (law_int d (by fun_prop : Continuous (fun z : ℝ ↦ 1272*z^2))) (f.val s) (by
      filter_upwards [d.support] with z hz
      have R := centered_second d q (z := z) (by linarith only [(abs_lt.mpr hz : |z| < 1/20)])
      rw [add_comm z,neg_add_eq_sub]
      exact R)
  rw [integral_const_mul,d.moment] at E
  rw [Front.loA,map_sub,sub_val,slice_mean]
  unfold f at E
  linarith only [E]

theorem center_payment (k : Tilt) :
    -1272*u.V ≤ read (mean k.K u.loA) u.P := by
  rw [read_mean]
  have H : (∫ _ : ℝ, -(1272*u.V) ∂k.K) ≤ ∫ s, (Borel.slice u.P u.loA).val s ∂k.K := by
    refine integral_mono_ae (integrable_const _) ((Borel.good _).integrable _) ?_
    filter_upwards [k.band] with s h
    exact (abs_le.mp (centered_mean d (abs_le.mpr h))).1
  rwa [integral_const,probReal_univ,one_smul,← neg_mul] at H

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.compress
#check @Reserve.centered_mean
#check @Reserve.center_payment
#print axioms Reserve.compress
#print axioms Reserve.centered_mean
#print axioms Reserve.center_payment
