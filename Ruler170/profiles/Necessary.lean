module

public import Profiles.Covering
public import Ruler170.Attainment

/-!
# Necessity, including atoms at either endpoint

Portmanteau is applied to closed thickenings. This avoids imposing any
boundary-null condition on empirical or limiting difference measures.
-/
@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace SparseRulers.Profiles
open Ruler170.Compactness

private theorem emp_support {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (ha : IsRuler n A) :
    (empirical n A : Measure ℝ) (Icc 0 1)ᶜ = 0 := by
  change (Real.toNNReal (1 / Real.sqrt n) •
    ∑ i ∈ A, Measure.dirac ((i:ℝ)/n)) (Icc 0 1)ᶜ = 0
  rw [smul_apply,sum_apply]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i hi
  have he : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast ha.1 _ hi)⟩
  simp [he]

private theorem emp_big {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (ha : IsRuler n A) :
    1 ≤ ((empirical n A).mass:ℝ) := by
  rw [empirical_mass,le_div_iff₀ (by positivity),one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast Reference.span_le_card_sq ha⟩

theorem necessary {μ : FiniteMeasure ℝ} {N : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hN : Tendsto N atTop atTop) (ha : ∀ i, 0 < N i ∧ IsRuler (N i) (A i))
    (hw : Tendsto (fun i ↦ empirical (N i) (A i)) atTop (𝓝 μ)) :
    Feasible (μ : Measure ℝ) := by
  let ν i := empirical (N i) (A i)
  have hc : Tendsto (fun i ↦ (ν i).mass) atTop (𝓝 μ.mass) :=
    FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hw
  have hm : 1 ≤ (μ.mass:ℝ) := ge_of_tendsto
    (NNReal.continuous_coe.continuousAt.tendsto.comp hc)
    (Eventually.of_forall fun i ↦ emp_big (ha i).1 (ha i).2)
  have hn : μ ≠ 0 := by
    intro h
    rw [h] at hm
    norm_num at hm
  constructor
  · have hlim : Tendsto (fun i ↦ (ν i : Measure ℝ) (Icc 0 1)) atTop
        (𝓝 ((μ : Measure ℝ) univ)) := by
      rw [←FiniteMeasure.ennreal_mass]
      apply (ENNReal.continuous_coe.continuousAt.tendsto.comp hc).congr
      intro i
      exact FiniteMeasure.ennreal_mass.trans
        (measure_of_measure_compl_eq_zero (emp_support (ha i).1 (ha i).2)).symm
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _),tsub_eq_zero_iff_le,←hlim.limsup_eq]
    exact FiniteMeasure.limsup_measure_closed_le_of_tendsto hw isClosed_Icc
  · let ξ := volume.restrict (Icc (-1:ℝ) 1)
    have hlim : Tendsto (fun i ↦ corr (ν i)) atTop (𝓝 (corr μ)) :=
      (tendsto_corr hn).tendsto.comp hw
    rw [←corr_eq]
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [hE.measure_eq_iSup_isCompact_of_ne_top (μ := ξ) (measure_ne_top _ _)]
    refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hcomp ↦ ?_
    apply le_trans _ (measure_mono hK)
    have hrad := tendsto_measure_cthickening_of_isClosed (μ:=(corr μ : Measure ℝ))
      ⟨1,one_pos,measure_ne_top _ _⟩ hcomp.isClosed
    apply ge_of_tendsto (hrad.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    filter_upwards [self_mem_nhdsWithin] with δ hd
    have hh := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hN
    have ev : ∀ᶠ i in atTop, ξ K ≤ (corr (ν i) : Measure ℝ) (Metric.cthickening δ K) := by
      filter_upwards [hh.eventually_lt_const (show 0 < δ from hd)] with i hi
      rw [corr_eq]
      unfold ξ
      rw [Measure.restrict_apply hcomp.measurableSet]
      exact covered_set (ha i).1 (ha i).2 _ hi.le
    exact (le_limsup_of_frequently_le ev.frequently).trans
      (FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim Metric.isClosed_cthickening)

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.necessary
