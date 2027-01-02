module

public import Ruler170.CylinderEnds
public import Ruler170.BandRepair

/-!
# Repairing both missing bands with one atom

A pre-existing lower density in the final cell supplies both directed
cross terms. The atom squared contributes only a nonnegative measure.
-/

@[expose] public section
open MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder
open SparseRulers Histogram Ruler170.Bands Ruler170.Dual

variable {r : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem repair (H : Guard μ r) (a : ℝ≥0) (e : endStrip r ≤ a • μ) :
    Feasible (μ + a • dirac 0) := by
  refine ⟨(H.keep a).support,?_⟩
  have E := (three r).trans (add_le_add H.covers
    (add_le_add e (Measure.map_mono e measurable_neg)))
  rw [correlation_eq,Measure.map_smul _ measurable_neg.aemeasurable] at E
  have scale (ν : Measure ℝ) [IsFiniteMeasure ν] :
      (a • dirac 0).conv ν = a • ν := by
    change ((a:ℝ≥0∞) • dirac 0).conv ν = _
    rw [Measure.conv_smul_left,Measure.dirac_zero_conv]
    rfl
  rw [Measure.map_add _ _ measurable_neg,Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_dirac' measurable_neg,neg_zero,Measure.add_conv,Measure.conv_add,Measure.conv_add,
    Measure.conv_comm μ (a • dirac 0),scale,scale,add_assoc]
  exact E.trans (add_le_add le_rfl (add_le_add le_rfl (Measure.le_add_right le_rfl)))

theorem upper (H : Guard μ r) (a : ℝ≥0) (e : endStrip r ≤ a • μ) :
    SparseRulers.Reference.rulerConstant ≤ μ.real (Set.Icc 0 1) + a := by
  refine (SparseRulers.Reference.rulerConstant_le_mass _ (repair H a e)).trans_eq ?_
  rw [measureReal_add_apply,measureReal_nnreal_smul_apply]
  simp [measureReal_def,Measure.dirac_apply' _ measurableSet_Icc]

end Ruler170.Cylinder
#print axioms Ruler170.Cylinder.upper
