module

public import Ruler170.TraceGeometry

/-!
# Switching from a rectangle to its diagonal slices

The second coordinate is first translated and reflected at a
fixed first coordinate. Use Fubini only over bounded intervals.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

variable {f w : ℝ → ℝ} {u v x : ℝ}

def slice (v : ℝ) (f w : ℝ → ℝ) (x s : ℝ) :=
  (band v s).indicator (fun z ↦ f s * w (2*z-s)) x

theorem translate (f w : ℝ → ℝ) (p : x ∈ bin u) (v : ℝ) :
    (∫ y in bin v, f (x-y) * w (x+y)) = ∫ s in zone (u-v), slice v f w x s := by
  rw [← integral_indicator (show MeasurableSet (bin v) from measurableSet_Ioo),
    ← integral_sub_left_eq_self _ volume x,
    ← integral_indicator (show MeasurableSet (zone (u-v)) from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards with s
  change _ = (zone (u-v)).indicator (slice v f w x) s
  by_cases e : x-s ∈ bin v
  · have L := in_zone p e
    rw [sub_sub_cancel] at L
    rw [indicator_of_mem e,indicator_of_mem L,slice,
      indicator_of_mem (show x ∈ band v s from e),sub_sub_cancel,show x+(x-s) = 2*x-s by ring]
  rw [indicator_of_notMem e]
  have z : slice v f w x s = 0 := indicator_of_notMem (show x ∉ band v s from e) _
  by_cases h : s ∈ zone (u-v) <;> simp [h,z]

theorem box_int {F : ℝ × ℝ → ℝ} (p : Continuous F)
    (a b c d : ℝ) : Integrable F ((volume.restrict (Ioo a b)).prod
      (volume.restrict (Ioo c d))) := by
  rw [Measure.prod_restrict]
  exact ((p.continuousOn).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem slice_int (p : Good f) (q : Continuous w) (u v : ℝ) :
    Integrable (Function.uncurry (slice v f w))
      ((volume.restrict (bin u)).prod (volume.restrict (zone (u-v)))) := by
  have E : Continuous (fun z : ℝ × ℝ ↦ w (2*z.1-z.2)) := q.comp (by fun_prop)
  have I := box_int E (u-dx/2) (u+dx/2) (u-v-dx) (u-v+dx)
  obtain ⟨C,c⟩ := p.bdd
  have H := I.bdd_mul (c := C) (p.meas.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (c z.2))
  have M : MeasurableSet {z : ℝ × ℝ | z.1-z.2 ∈ bin v} :=
    (measurable_fst.sub measurable_snd) measurableSet_Ioo
  refine (H.indicator M).congr (ae_of_all _ fun z ↦ ?_)
  by_cases h : z.1-z.2 ∈ bin v <;> simp [Function.uncurry,slice,band,h]

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.slice_int
