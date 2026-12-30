module

public import Ruler170.CylinderRulers
public import Ruler170.ReferenceMeasure

/-! Una comparación en la banda extrema. Las dos cotas inferiores
para la misma medida se aplican a coordenadas distintas, por lo que
no se necesita que sus soportes sean disjuntos. -/

@[expose] public section
open Real MeasureTheory Measure Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder.Tip
open Bands Ruler170.Dual SparseRulers

variable {r : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem join {s t : Set ℝ} (ms : MeasurableSet s)
    (a : (volume : Measure ℝ).restrict s ≤ μ) (b : volume.restrict t ≤ μ) :
    volume.restrict (s ∪ t) ≤ μ := by
  calc
    _ = (volume.restrict (s ∪ t)).restrict s +
        (volume.restrict (s ∪ t)).restrict sᶜ := (restrict_add_restrict_compl ms).symm
    _ ≤ μ.restrict s + μ.restrict sᶜ := by
      apply add_le_add
      · apply le_trans _ (restrict_mono_measure a s)
        rw [restrict_restrict ms,restrict_restrict ms]
        exact restrict_mono_set _ fun x hx ↦ ⟨hx.1,hx.1⟩
      apply le_trans _ (restrict_mono_measure b sᶜ)
      rw [restrict_restrict ms.compl,restrict_restrict ms.compl]
      exact restrict_mono_set _ fun x hx ↦ ⟨hx.1,hx.2.resolve_left hx.1⟩
    _ = μ := restrict_add_restrict_compl ms

theorem band_cover (i : seg r ≤ correlation μ) (e : endStrip r ≤ correlation μ) :
    seg 1 ≤ correlation μ := by
  have n := Measure.map_mono e measurable_neg
  rw [correlation_even,opposite] at n
  apply le_trans _ (join measurableSet_Icc i (join measurableSet_Icc e n))
  refine restrict_mono_set _ ?_
  intro x hx
  rcases le_total x (-r) with h|h
  · exact Or.inr (Or.inr ⟨hx.1,h⟩)
  rcases le_total r x with k|k
  · exact Or.inr (Or.inl ⟨k,hx.2⟩)
  exact Or.inl ⟨h,k⟩

theorem from_density {T : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {A : Set ℝ}
    (mT : Measurable T) (mA : MeasurableSet A) {d : ℝ → ℝ≥0∞} (md : Measurable d)
    (a : volume.withDensity d ≤ ν)
    (k : ∀ t ∈ A, 1 ≤ ∫⁻ x, d (T x+t) ∂μ) :
    volume.restrict A ≤ (μ.prod ν).map (fun z : ℝ × ℝ ↦ z.2-T z.1) := by
  apply Measure.le_iff.mpr
  intro B mb
  let f : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ B.indicator (fun v ↦ d (T x+v)) t
  have mf : Measurable (Function.uncurry f) := by
    exact (md.comp ((mT.comp measurable_snd).add measurable_fst)).indicator
      (mb.preimage measurable_fst)
  have cut : MeasurableSet ((fun z : ℝ × ℝ ↦ z.2-T z.1) ⁻¹' B) :=
    mb.preimage (by fun_prop)
  rw [restrict_apply mb,← lintegral_indicator_one (mb.inter mA),
    map_apply (by fun_prop) mb,prod_apply cut]
  calc
    _ ≤ ∫⁻ t, ∫⁻ x, f t x ∂μ := by
      apply lintegral_mono
      intro t
      by_cases h : t ∈ B ∩ A
      · simp only [indicator_of_mem h,Pi.one_apply,f,indicator_of_mem h.1]
        exact k t h.2
      rw [indicator_of_notMem h]
      exact bot_le
    _ = ∫⁻ x, ∫⁻ t, f t x ∂volume ∂μ :=
      lintegral_lintegral_swap (f:=f) mf.aemeasurable
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      let S := (fun y : ℝ ↦ y-T x) ⁻¹' B
      have mS : MeasurableSet S := mb.preimage (by fun_prop)
      refine le_trans (le_of_eq ?_) (a S)
      rw [withDensity_apply d mS,← lintegral_indicator mS,
        ← lintegral_add_left_eq_self (S.indicator d) (T x)]
      apply lintegral_congr
      intro t
      have h : T x+t ∈ S ↔ t ∈ B := by simp [S]
      by_cases q : t ∈ B
      · exact (indicator_of_mem q (fun v ↦ d (T x+v))).trans (indicator_of_mem (h.mpr q) d).symm
      exact (indicator_of_notMem q _).trans (indicator_of_notMem (mt h.mp q) d).symm

theorem at_end {d : ℝ → ℝ≥0∞} (md : Measurable d)
    (a : volume.withDensity d ≤ μ)
    (k : ∀ t ∈ Icc r 1, 1 ≤ ∫⁻ x, d (x+t) ∂μ) :
    endStrip r ≤ correlation μ :=
  from_density (T:=id) measurable_id measurableSet_Icc md a k

end Ruler170.Cylinder.Tip
#print axioms Ruler170.Cylinder.Tip.at_end
