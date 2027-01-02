module

public import Ruler170.AffineCenter
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-!
# A worst set for the scalar test

Finite signed actions need not be absolutely continuous. Hahn
decomposition attains the infimum over arbitrary Borel masks.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Worst

theorem split (μ : Measure ℝ) [IsFiniteMeasure μ] {s : Set ℝ} (h : MeasurableSet s) :
    lift (μ.restrict s) + lift (μ.restrict sᶜ) = lift μ := by
  rw [← lift_sum]
  exact lift_eq (Measure.restrict_add_restrict_compl h)

theorem part {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) :
    lift (ν-μ) + lift μ = lift ν := by
  rw [← lift_sum]
  exact lift_eq (Measure.sub_add_cancel_of_le h)

theorem evaluate_set (μ : Measure ℝ) [IsFiniteMeasure μ] {s : Set ℝ}
    (h : MeasurableSet s) : read (Branches.window s h) (lift μ) = μ.real s := by
  rw [evaluate,Branches.window]
  simp only [integral_indicator h,setIntegral_const,smul_eq_mul,mul_one]

theorem attains (m : X) :
    ∃ (P N : Measure ℝ) (_ : IsFiniteMeasure P) (_ : IsFiniteMeasure N)
      (s : Set ℝ) (t : MeasurableSet s),
      m = lift P - lift N ∧ read (Branches.window s t) m = -N.real univ := by
  obtain ⟨μ,ν,i,j,rfl⟩ := Borel.difference m
  obtain ⟨s,h⟩ := exists_isHahnDecomposition μ ν
  let P := μ.restrict sᶜ - ν.restrict sᶜ
  let N := ν.restrict s - μ.restrict s
  refine ⟨P,N,inferInstance,inferInstance,s,h.measurableSet,?_,?_⟩
  · apply detect
    intro f
    have H := congrArg (read f) (split μ h.measurableSet)
    have G := congrArg (read f) (split ν h.measurableSet)
    have U : read f (lift P + lift (ν.restrict sᶜ)) = _ :=
      congrArg (read f) (part h.ge_on_compl)
    have V : read f (lift N + lift (μ.restrict s)) = _ :=
      congrArg (read f) (part h.le_on)
    rw [minus,minus]
    rw [add] at H G U V
    linarith only [H,G,U,V]
  · have H : (N + μ.restrict s).real univ = (ν.restrict s).real univ :=
      congrArg (fun m : Measure ℝ ↦ m.real univ) (Measure.sub_add_cancel_of_le h.le_on)
    rw [measureReal_add_apply,measureReal_restrict_apply_univ,measureReal_restrict_apply_univ] at H
    rw [minus,evaluate_set,evaluate_set]
    linarith only [H]

end Worst
end Ruler170.Affine
#print axioms Ruler170.Affine.Worst.attains
