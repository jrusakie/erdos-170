module

public import Ruler170.Windows
public import Ruler170.Pairing
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The actual truncated density of the cross measure

The greatest common submeasure in Dual.lean is dominated by Lebesgue
measure on the terminal interval. Take a pointwise bounded representative
of its density. All singular mass stays in the overflow.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section

namespace Ruler170.Split
open Windows Reduction Ruler170.Dual Stationary

def base (b : ℝ) : Measure ℝ := volume.restrict (Icc b 1)
def rate (μ : Measure ℝ) (b : ℝ) (t : ℝ) :=
  min (((clipped μ b).rnDeriv (base b) t).toReal) 1
def density (μ : Measure ℝ) (b : ℝ) :=
  (Icc b 1).indicator (fun t ↦ rate μ b t / initial μ)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {h p : ℝ → ℝ}

instance (b : ℝ) : IsFiniteMeasure (base b) := by unfold base; infer_instance

omit [IsFiniteMeasure μ] in
theorem limits (ha : 0 < initial μ) (b t : ℝ) :
    0 ≤ density μ b t ∧ density μ b t ≤ 1 / initial μ := by
  by_cases e : t ∈ Icc b 1
  · rw [density,indicator_of_mem e]
    exact ⟨div_nonneg (le_min ENNReal.toReal_nonneg zero_le_one) ha.le,
      div_le_div_of_nonneg_right (min_le_right _ _) ha.le⟩
  rw [density,indicator_of_notMem e]
  exact ⟨le_rfl,by positivity⟩

omit [IsFiniteMeasure μ] in
theorem bounded (ha : 0 < initial μ) (b : ℝ) : Piece b (density μ b) := by
  refine ⟨?_,⟨1 / initial μ, fun t ↦ ?_⟩,fun _ e ↦ indicator_of_notMem e _⟩
  · exact ((((measurable_rnDeriv _ _).ennreal_toReal.min measurable_const).div_const
        (initial μ))).indicator measurableSet_Icc
  rw [abs_of_nonneg (limits ha b t).1]
  exact (limits ha b t).2

theorem rate_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) :
    rate μ b =ᵐ[base b] fun t ↦ ((clipped μ b).rnDeriv (base b) t).toReal := by
  have cmp : clipped μ b ≤ base b := (clipping μ b).2
  filter_upwards [rnDeriv_le_one_of_le cmp] with t ht
  have h := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞) ht
  exact min_eq_left (by simpa using h)

theorem read (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) {S : Set ℝ}
    (hs : MeasurableSet S) :
    (∫ t in S, density μ b t) = (clipped μ b).real S / initial μ := by
  have cmp : clipped μ b ≤ base b := (clipping μ b).2
  rw [density,integral_indicator measurableSet_Icc,restrict_restrict measurableSet_Icc,
    inter_comm,← restrict_restrict hs,integral_div]
  have sub : rate μ b =ᵐ[(base b).restrict S]
      fun t ↦ ((clipped μ b).rnDeriv (base b) t).toReal :=
    ae_restrict_of_ae (rate_ae μ b)
  change (∫ t in S, rate μ b t ∂base b) / _ = _
  rw [integral_congr_ae sub,setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le cmp)]

theorem whole (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) :
    (∫ t, density μ b t) = (clipped μ b).real univ / initial μ := by
  simpa only [setIntegral_univ] using read μ b MeasurableSet.univ

theorem on_null (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Set ℝ}
    (hs : MeasurableSet S) (hx : S ⊆ Icc b 1) (hz : volume S = 0) :
    (overflow μ b) S = (cross μ) S := by
  have c := clipping μ b
  have z : clipped μ b S = 0 :=
    le_zero_iff.mp (((c.2.trans Measure.restrict_le_self) S).trans hz.le)
  have e := congrArg (fun m : Measure ℝ ↦ m S) c.1
  simpa only [add_apply,z,zero_add,restrict_apply hs,inter_eq_left.mpr hx] using e

theorem on_atom (μ : Measure ℝ) [IsFiniteMeasure μ] (hb : b ≤ 1) :
    (overflow μ b) {b} = (cross μ) {b} :=
  on_null μ (measurableSet_singleton _) (singleton_subset_iff.mpr ⟨le_rfl,hb⟩) (by simp)

end Ruler170.Split
#print axioms Ruler170.Split.read
#print axioms Ruler170.Split.on_atom
