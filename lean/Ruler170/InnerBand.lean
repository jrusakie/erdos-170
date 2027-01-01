module

public import Ruler170.Realization

/-!
# Comparing a measure with length on a shorter interval

There are two distinct nonnegative measures. The surplus above length
on the inner band pays for the overflow in both orientations. The outer
bands have their original length and enter only through a sup norm.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Bands
open Ruler170.Dual

def seg (r : ℝ) : Measure ℝ := volume.restrict (Icc (-r) r)

instance finite_seg (r : ℝ) : IsFiniteMeasure (seg r) := by
  unfold seg
  infer_instance

def strip (r : ℝ) := seg 1 - seg r

instance finite_strip (r : ℝ) : IsFiniteMeasure (strip r) := by
  unfold strip
  infer_instance

def extra (μ : Measure ℝ) (r : ℝ) := correlation μ - seg r

instance finite_extra (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    IsFiniteMeasure (extra μ r) := by
  unfold extra
  infer_instance

structure Guard (μ : Measure ℝ) (r : ℝ) : Prop where
  support : μ (Icc (0:ℝ) 1)ᶜ = 0
  lo : 0 ≤ r
  hi : r ≤ 1
  covers : seg r ≤ correlation μ

theorem flip_seg (r : ℝ) : (seg r).map Neg.neg = seg r := by
  have E : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-r) r = Icc (-r) r := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  have G := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg
    (measurableSet_Icc (a := -r) (b := r))
  rw [E,Measure.map_neg_eq_self] at G
  exact G.symm

theorem amount {r : ℝ} (hr : 0 ≤ r) : (seg r).real univ = 2*r := by
  rw [seg,measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem inside {r : ℝ} (hr : r ≤ 1) : seg r ≤ seg 1 :=
  Measure.restrict_mono_set _ (Icc_subset_Icc (neg_le_neg hr) hr)

theorem split {r : ℝ} (hr : r ≤ 1) : strip r + seg r = seg 1 :=
  Measure.sub_add_cancel_of_le (inside hr)

theorem depth {r : ℝ} (hl : 0 ≤ r) (hr : r ≤ 1) :
    (strip r).real univ = 2*(1-r) := by
  have H := congrArg (fun m : Measure ℝ ↦ m.real univ) (split hr)
  rw [measureReal_add_apply,amount hl,amount zero_le_one] at H
  linarith

theorem strip_range (r : ℝ) : ∀ᵐ x ∂strip r, x ∈ Icc (-1:ℝ) 1 :=
  ae_mono (show strip r ≤ seg 1 from Measure.sub_le) (ae_restrict_mem measurableSet_Icc)

namespace Guard

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {r b : ℝ}

omit [IsFiniteMeasure μ] in
theorem balance (h : Guard μ r) : extra μ r + seg r = correlation μ :=
  Measure.sub_add_cancel_of_le h.covers

theorem symmetric (h : Guard μ r) : (extra μ r).map Neg.neg = extra μ r := by
  have H := Measure.map_add (extra μ r) (seg r) measurable_neg
  rw [h.balance,correlation_even,flip_seg] at H
  calc
    _ = (extra μ r).map Neg.neg + seg r - seg r := Measure.add_sub_cancel.symm
    _ = extra μ r := by rw [← H]; rfl

omit [IsFiniteMeasure μ] in
theorem support_extra (h : Guard μ r) : ∀ᵐ t ∂extra μ r, t ∈ Icc (-1:ℝ) 1 := by
  apply ae_mono (show extra μ r ≤ correlation μ from Measure.sub_le)
  apply (ae_map_iff (by fun_prop) measurableSet_Icc).mpr
  have H : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr h.support
  filter_upwards [quasiMeasurePreserving_fst.ae H,quasiMeasurePreserving_snd.ae H] with z h₁ h₂
  change 0 ≤ z.1 ∧ z.1 ≤ 1 at h₁
  change 0 ≤ z.2 ∧ z.2 ≤ 1 at h₂
  exact ⟨by linarith,by linarith⟩

theorem paid (h : Guard μ r) (b : ℝ) :
    overflow μ b ≤ (extra μ r).restrict (Icc b 1) := by
  apply Measure.sub_le_of_le_add
  have H := Measure.restrict_mono_measure (s := Icc b 1) (cross_le μ)
  rw [← h.balance,restrict_add] at H
  exact H.trans (add_le_add le_rfl (Measure.restrict_mono_measure (show seg r ≤ volume from
    Measure.restrict_le_self) _))

theorem both (h : Guard μ r) (hb : 0 < b) :
    overflow μ b + (overflow μ b).map Neg.neg ≤ extra μ r := by
  have le := h.paid b
  have neg := Measure.map_mono le measurable_neg
  have E : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-1) (-b) = Icc b 1 := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  have H := Measure.restrict_map (μ := extra μ r) measurable_neg
    (measurableSet_Icc (a := (-1:ℝ)) (b := -b))
  rw [h.symmetric,E] at H
  rw [← H] at neg
  have D : Disjoint (Icc b 1) (Icc (-1) (-b)) := by
    rw [Set.disjoint_left]
    intro x h₁ h₂
    linarith [h₁.1,h₂.2]
  refine (add_le_add le neg).trans ?_
  rw [← restrict_union D measurableSet_Icc]
  exact Measure.restrict_le_self

end Guard
end Ruler170.Bands

#print axioms Ruler170.Bands.Guard.both
