module

public import Ruler170.Intervals

/-!
# Deleting a terminal filling measure after localization

Every coordinate of the initial law is unchanged. The remaining
inequalities in the data are monotone. These are the final estimates
D1 through D10. The mixed differences in an individual leaf need not
have this property.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Bands
open Reduction Windows Ruler170.Dual Ruler170.Localization

theorem smaller {μ ν : Measure ℝ} [IsFiniteMeasure ν] (h : μ ≤ ν) (S : Set ℝ) :
    μ.real S ≤ ν.real S :=
  ENNReal.toReal_mono (measure_ne_top _ _) (h S)

theorem shrink {μ ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (h : μ ≤ ν) : μ-τ ≤ ν-τ :=
  Measure.sub_le_of_le_add (h.trans (Measure.sub_le_iff_le_add.mp le_rfl))

theorem corr_mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) :
    correlation μ ≤ correlation ν :=
  Measure.map_mono (Measure.prod_mono h h) (by fun_prop)

theorem cross_mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) :
    cross μ ≤ cross ν :=
  Measure.map_mono (Measure.prod_mono (Measure.restrict_mono_measure h _)
    (Measure.restrict_mono_measure h _)) (by fun_prop)

theorem waste_mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) (t : ℝ) : waste μ t ≤ waste ν t :=
  mul_le_mul_of_nonneg_left (smaller (shrink (corr_mono h)) _) (by norm_num)

variable {a b : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem trim (h : μ ≤ ν) (e : front μ = front ν) (d : Data a b ν) : Data a b μ := by
  have I : initial μ = initial ν := by rw [← front_mass,← front_mass,e]
  have C : centre μ = centre ν := by
    change (∫ x, x ∂front μ) / initial μ = (∫ x, x ∂front ν) / initial ν
    rw [e,I]
  have V : variance μ = variance ν := by
    change second μ (centre μ) / initial μ = second ν (centre ν) / initial ν
    rw [second,second,C,e,I]
  have P (x : ℝ) : probability μ x = probability ν x := by
    simp only [probability,Windows.count,e,I]
  have O : overflow μ b ≤ overflow ν b := shrink (Measure.restrict_mono_measure (cross_mono h) _)
  have m (S : Set ℝ) : (cross μ).real S / initial μ ≤ (cross ν).real S / initial ν := by
    rw [I]
    exact div_le_div_of_nonneg_right (smaller (cross_mono h) S) measureReal_nonneg
  have r (S : Set ℝ) : (overflow μ b).real S / initial μ ≤
      (overflow ν b).real S / initial ν := by
    rw [I]
    exact div_le_div_of_nonneg_right (smaller O S) measureReal_nonneg
  have G : gap μ b ≤ gap ν b := by rw [gap_eq,gap_eq]; exact m _
  have K : Common μ := by
    refine ⟨I.trans_le d.upper,?_,?_,?_,?_,?_,?_,?_,
      (smaller h _).trans d.g16,(smaller h _).trans d.g18,(smaller h _).trans d.g20,
      (smaller h _).trans d.w60,(smaller h _).trans d.w80,(smaller h _).trans d.w100,
      (smaller h _).trans d.w120,(smaller h _).trans d.w140,
      (waste_mono h _).trans d.s16,(waste_mono h _).trans d.s20,(waste_mono h _).trans d.s40⟩
    · rw [e]; exact d.moment
    · rw [I]; exact (smaller h _).trans d.w15
    · rw [I]; exact (smaller h _).trans d.w20
    · rw [I]; exact (smaller h _).trans d.w25
    · rw [I]; exact (smaller h _).trans d.w30
    · rw [I]; exact (smaller h _).trans d.w35
    · rw [I]; exact (smaller h _).trans d.w40
  refine ⟨K,d.low.trans_eq I.symm,I.trans_le d.high,?_,?_,V.trans_le d.var_le,C.trans_le d.mean_le,
    (P _).trans_le d.tail15,(P _).trans_le d.tail20,(P _).trans_le d.tail25,
    (P _).trans_le d.tail30,(P _).trans_le d.tail35,(P _).trans_le d.tail40,
    ?_,G.trans d.gap_hi,?_,(r _).trans d.excess,(r _).trans d.later,?_,(m _).trans d.absolute⟩
  · rw [I]; exact d.diff_lo
  · rw [I]; exact d.diff_hi
  · rw [gap_eq]; exact div_nonneg measureReal_nonneg measureReal_nonneg
  · rw [I]; exact (add_le_add_right G _).trans d.total
  · rw [V]; exact (m _).trans d.small

end Ruler170.Bands

#print axioms Ruler170.Bands.trim
