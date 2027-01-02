module

public import Ruler170.BandChoice

/-!
# An asymmetric terminal repair

The elementary product of an atom and a terminal strip is the repair
used in SparseRulers.Histogram. Here the two masses have different
orders of magnitude. Only the atom is retained in the final estimate.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped ENNReal NNReal
noncomputable section

namespace Ruler170.Bands
open Reduction Windows Ruler170.Dual SparseRulers

def endStrip (r : ℝ) : Measure ℝ := volume.restrict (Icc r 1)

instance finiteEnd (r : ℝ) : IsFiniteMeasure (endStrip r) := by
  unfold endStrip
  infer_instance

theorem end_support {r : ℝ} (h : 0 ≤ r) : endStrip r (Icc (0:ℝ) 1)ᶜ = 0 := by
  apply mem_ae_iff.mp
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ x ↦ Icc_subset_Icc h le_rfl x

theorem opposite (r : ℝ) :
    (endStrip r).map Neg.neg = volume.restrict (Icc (-1) (-r)) := by
  have E : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-1) (-r) = Icc r 1 := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  have H := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg
    (measurableSet_Icc (a := (-1:ℝ)) (b := -r))
  rw [E,Measure.map_neg_eq_self] at H
  exact H.symm

theorem three (r : ℝ) : seg 1 ≤ seg r + (endStrip r + (endStrip r).map Neg.neg) := by
  rw [opposite]
  have sub : Icc (-1:ℝ) 1 ⊆ Icc (-r) r ∪ (Icc r 1 ∪ Icc (-1) (-r)) := by
    intro x hx
    rcases le_total x (-r) with p|p
    · exact Or.inr (Or.inr ⟨hx.1,p⟩)
    rcases le_total r x with q|q
    · exact Or.inr (Or.inl ⟨q,hx.2⟩)
    exact Or.inl ⟨p,q⟩
  refine (Measure.restrict_mono_set _ sub).trans ?_
  exact (Measure.restrict_union_le _ _).trans
    (add_le_add_right (Measure.restrict_union_le _ _) _)

theorem diagonal (μ ν α β : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    μ.conv α + ν.conv β ≤ (μ+ν).conv (α+β) := by
  rw [Measure.add_conv,Measure.conv_add,Measure.conv_add]
  exact add_le_add (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl)

theorem opposite_product (a b : ℝ≥0) (hab : a*b = 1) (r : ℝ) :
    endStrip r + (endStrip r).map Neg.neg ≤
      correlation (a • dirac 0 + b • endStrip r) := by
  have scale (l m : ℝ≥0) (X Y : Measure ℝ) [IsFiniteMeasure X] [IsFiniteMeasure Y] :
      (l • X).conv (m • Y) = (l*m) • X.conv Y := by
    change ((l:ℝ≥0∞) • X).conv ((m:ℝ≥0∞) • Y) = (((l*m:ℝ≥0):ℝ≥0∞) • X.conv Y)
    rw [Measure.conv_smul_left,Measure.conv_smul_right,smul_smul,ENNReal.coe_mul]
  rw [correlation_eq,Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_dirac' measurable_neg,neg_zero,add_comm (a • dirac 0) (b • endStrip r)]
  refine le_trans ?_ (diagonal _ _ _ _)
  rw [scale,scale,Measure.dirac_zero_conv,Measure.conv_dirac_zero,mul_comm b a,hab,one_smul,one_smul]

variable {r : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem Guard.finish (h : Guard μ r) (a b : ℝ≥0) (hab : a*b = 1) :
    Feasible (μ + a • dirac 0 + b • endStrip r) := by
  constructor
  · simp [h.support,end_support h.lo,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
  · rw [add_assoc,Measure.map_add _ _ measurable_neg]
    have K := (three r).trans (add_le_add h.covers (opposite_product a b hab r))
    rw [correlation_eq,correlation_eq] at K
    exact K.trans (diagonal _ _ _ _)

theorem Guard.keep (h : Guard μ r) (a : ℝ≥0) : Guard (μ + a • dirac 0) r := by
  refine ⟨?_,h.lo,h.hi,h.covers.trans (corr_mono (Measure.le_add_right le_rfl))⟩
  simp [h.support,Measure.dirac_apply' _ measurableSet_Icc.compl]

end Ruler170.Bands

#print axioms Ruler170.Bands.Guard.finish
#print axioms Ruler170.Bands.Guard.keep
