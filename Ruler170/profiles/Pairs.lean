module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Tactic.Linarith

/-!
# An identity atom and a punctured symmetric gap

At zero only equal pairs count. In a symmetric gap, both arguments
of almost every contributing pair must avoid the atom.
-/
@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace Ruler170.Pairs
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]

noncomputable abbrev diff (μ : Measure G) := μ.conv (μ.map Neg.neg)

theorem disintegrate (μ : Measure G) [IsFiniteMeasure μ] {E : Set G} (hE : MeasurableSet E) :
    diff μ E = ∫⁻ x, μ ((fun y ↦ x-y) ⁻¹' E) ∂μ := by
  rw [diff,Measure.conv,Measure.map_apply measurable_add hE,
    Measure.prod_apply (measurable_add hE)]
  apply lintegral_congr
  intro x
  rw [Measure.map_apply measurable_neg (measurable_prodMk_left (measurable_add hE))]
  congr 1
  ext y
  simp only [Set.mem_preimage,sub_eq_add_neg]

theorem total (μ : Measure G) [IsFiniteMeasure μ] : diff μ Set.univ = μ Set.univ ^ 2 := by
  rw [disintegrate μ MeasurableSet.univ]
  simp only [Set.preimage_univ,lintegral_const,pow_two]

variable [MeasurableSingletonClass G]

theorem diagonal (μ : Measure G) [IsFiniteMeasure μ]
    (only0 : ∀ x : G, x ≠ 0 → μ {x} = 0) : diff μ {0} = μ {0} ^ 2 := by
  have h : MeasurableSet ({0} : Set G) := measurableSet_singleton _
  rw [disintegrate μ h,pow_two,←lintegral_indicator_const h]
  apply lintegral_congr
  intro x
  rw [show (fun y ↦ x-y) ⁻¹' {0} = {x} by ext y; simp [sub_eq_zero,eq_comm]]
  by_cases hx : x = 0
  · subst x
    simp
  · simp [hx,only0 _ hx]

theorem in_gap (μ : Measure G) [IsFiniteMeasure μ] {E : Set G} (hE : MeasurableSet E)
    (hs : ∀ x : G, -x ∈ E ↔ x ∈ E) (hn : μ E = 0) :
    diff μ E ≤ μ ({0}ᶜ : Set G) ^ 2 := by
  have h : MeasurableSet ({0}ᶜ : Set G) := (measurableSet_singleton _).compl
  rw [disintegrate μ hE,pow_two,←lintegral_indicator_const h]
  have hae : ∀ᵐ x ∂μ, x ∉ E := by simpa [ae_iff] using hn
  apply lintegral_mono_ae
  filter_upwards [hae] with x hx
  by_cases hz : x = 0
  · subst x
    rw [show (fun y : G ↦ 0-y) ⁻¹' E = E by ext y; simp [hs],hn]
    exact bot_le
  · rw [Set.indicator_of_mem (by simpa using hz : x ∈ ({0}ᶜ : Set G))]
    apply measure_mono
    rintro y hy (h : y = 0)
    subst y
    exact hx (by simpa using hy)

end Ruler170.Pairs
#print axioms Ruler170.Pairs.in_gap
