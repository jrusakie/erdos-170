module

public import Ruler170.GradientCross

/-!
# The regular part of a first derivative on the mesh square

The array may be nonsymmetric. Extend it by zero to the full plane.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable (A : Array2) {f : ℝ → ℝ}

def body (f : ℝ → ℝ) (x : ℝ) := ∫ y, f y * A.masked (x,y)

theorem measurable : Measurable A.masked := A.meas.indicator box_meas

theorem bounded : ∃ C : ℝ, ∀ z, |A.masked z| ≤ C := by
  obtain ⟨C,c⟩ := A.bound
  refine ⟨C,fun z ↦ ?_⟩
  by_cases e : z ∈ box
  · rw [Array2.masked,indicator_of_mem e]
    exact c _ _
  rw [Array2.masked,indicator_of_notMem e,abs_zero]
  exact (abs_nonneg _).trans (c 0 0)

theorem row_good (x : ℝ) : Good fun y ↦ A.masked (x,y) := by
  obtain ⟨C,c⟩ := bounded A
  exact ⟨(measurable A).comp (measurable_const.prodMk measurable_id),C,fun y ↦ c (x,y)⟩

theorem row (x : ℝ) : Signal fun y ↦ A.masked (x,y) := by
  have E := row_good A x
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  have h : (fun y ↦ A.masked (x,y)) = mesh.indicator (fun y ↦ A.masked (x,y)) := by
    funext y
    by_cases e : y ∈ mesh
    · rw [indicator_of_mem e]
    rw [indicator_of_notMem e,Array2.masked,indicator_of_notMem (show (x,y) ∉ box from fun t ↦ e t.2)]
  refine ⟨E,?_⟩
  rw [h]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (E.integrable _)

theorem body_signal (u : Signal f) : Signal (body A f) := by
  obtain ⟨C,c⟩ := bounded A
  have E : StronglyMeasurable (fun z : ℝ × ℝ ↦ f z.2 * A.masked z) :=
    ((u.good.meas.comp measurable_snd).mul (measurable A)).stronglyMeasurable
  have H : Good (body A f) := by
    refine ⟨E.integral_prod_right'.measurable,∫ t, |f t| * C,fun x ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (u.first.abs.mul_const C) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (c (x,y)) (abs_nonneg _))
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  have h : body A f = mesh.indicator (body A f) := by
    funext x
    by_cases e : x ∈ mesh
    · rw [indicator_of_mem e]
    rw [indicator_of_notMem e]
    simp [body,Array2.masked,box,e]
  refine ⟨H,?_⟩
  rw [h]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (H.integrable _)

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.body_signal
