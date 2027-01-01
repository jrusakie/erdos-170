module

public import MeasureGrid

/-!
# An endpoint obstruction for arbitrary feasible measures

The strict lower endpoint of the lag interval is essential. The lemma
applies to the exact feasibility predicate used by the variational theorem.
It does not assume absolute continuity, minimality or an atom at zero.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal

namespace Ruler170.Endpoint
open SparseRulers

theorem difference_map (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1 - z.2) = μ.conv (μ.map (fun x ↦ -x)) := by
  have he := Measure.map_prod_map μ μ measurable_id measurable_neg
  rw [Measure.map_id] at he
  rw [Measure.conv, he, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, sub_eq_add_neg]

/-- Every lag strictly above `1 - r` requires a point at each end. -/
theorem masses {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Feasible μ)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r ≤ μ.real (Ico 0 r) * μ.real (Ioc (1-r) 1) := by
  have hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hμ.1
  have hp : ∀ᵐ z ∂μ.prod μ, z ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2 ?_
    filter_upwards [hs] with x hx
    filter_upwards [hs] with y hy
    exact ⟨hx, hy⟩
  have hl := hμ.2 (Ioc (1-r) 1)
  have he : Ioc (1-r) 1 ⊆ Icc (-1:ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  rw [← difference_map, Measure.map_apply (by fun_prop) measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr he] at hl
  have sub : (μ.prod μ) ((fun z : ℝ × ℝ ↦ z.1 - z.2) ⁻¹' Ioc (1-r) 1) ≤
      (μ.prod μ) (Ioc (1-r) 1 ×ˢ Ico 0 r) := by
    apply measure_mono_ae
    filter_upwards [hp] with z hz
    intro h
    change 1-r < z.1-z.2 ∧ z.1-z.2 ≤ 1 at h
    change (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) at hz
    exact ⟨⟨by linarith [h.1, hz.2.1], hz.1.2⟩, hz.2.1, by linarith [h.1, hz.1.2]⟩
  have bound := ENNReal.toReal_mono (measure_ne_top _ _) (hl.trans sub)
  change volume.real (Ioc (1-r) 1) ≤ (μ.prod μ).real (Ioc (1-r) 1 ×ˢ Ico 0 r) at bound
  rw [Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel, measureReal_prod_prod,
    mul_comm] at bound
  exact bound

/-- A positive first point of the support would leave an interval of missing lags. -/
theorem no_initial_gap {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Feasible μ)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (hempty : μ.real (Ico 0 y) = 0) : y = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne hy (Ne.symm h)
  have key := masses hμ hp hy'
  rw [hempty, zero_mul] at key
  exact hp.not_ge key

/-- If the last interval has mass `r/a` and the first one has mass `a-γ`,
a nonnegative gap mass `γ` must vanish. -/
theorem no_gap_mass {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Feasible μ)
    {r a γ : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 < a) (hg : 0 ≤ γ)
    (hl : μ.real (Ico 0 r) = a-γ) (hu : μ.real (Ioc (1-r) 1) = r/a) :
    γ = 0 := by
  have key := masses hμ hr hr'
  rw [hl, hu, ← mul_div_assoc, le_div_iff₀ ha] at key
  by_contra h
  have hp := mul_pos (lt_of_le_of_ne hg (Ne.symm h)) hr
  linarith

end Ruler170.Endpoint
