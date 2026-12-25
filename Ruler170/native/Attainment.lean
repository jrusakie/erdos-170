module

public import FormalConjectures.ErdosProblems.«170»
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Attainment of the variational value (additional 4.36 proof)

The exact series proof needs only an infimum. This supplement proves that
the infimum is a minimum, including for measures with endpoint atoms.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Ruler170.Compactness
open SparseRulers SparseRulers.Reference

private abbrev FM := FiniteMeasure ℝ

private theorem difference (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1-z.2) = μ.conv (μ.map (fun x ↦ -x)) := by
  have he := Measure.map_prod_map μ μ measurable_id measurable_neg
  rw [Measure.map_id] at he
  rw [Measure.conv, he, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, sub_eq_add_neg]

/-- Normalize in order to use the product theorem for probabilities. -/
noncomputable def corr (μ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  (μ.mass*μ.mass) • (μ.normalize.prod μ.normalize).toFiniteMeasure.map
    (fun z : ℝ × ℝ ↦ z.1-z.2)

theorem corr_eq (μ : FiniteMeasure ℝ) :
    (corr μ : Measure ℝ) = (μ : Measure ℝ).conv ((μ : Measure ℝ).map (fun x ↦ -x)) := by
  have he : (μ : Measure ℝ) = μ.mass • (μ.normalize : Measure ℝ) :=
    congrArg (fun x : FM ↦ (x : Measure ℝ)) μ.self_eq_mass_smul_normalize
  rw [corr, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map]
  change (μ.mass*μ.mass) • (((μ.normalize : Measure ℝ).prod μ.normalize).map
    (fun z : ℝ × ℝ ↦ z.1-z.2)) = _
  rw [difference, he, Measure.map_smul _ measurable_neg.aemeasurable]
  change (((μ.mass*μ.mass:ℝ≥0):ℝ≥0∞) • _) =
    ((μ.mass:ℝ≥0∞) • (μ.normalize : Measure ℝ)).conv
      ((μ.mass:ℝ≥0∞) • (μ.normalize : Measure ℝ).map Neg.neg)
  rw [Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ENNReal.coe_mul]

theorem tendsto_corr {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) :
    ContinuousAt corr μ := by
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto
    (tendsto_id (x := 𝓝 μ)) hm
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (μ.normalize,μ.normalize)).comp
    (hn.prodMk_nhds hn)
  have he := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp hp
  have ht := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ he
    (f := fun z : ℝ × ℝ ↦ z.1-z.2) (by fun_prop)
  have hc := FiniteMeasure.continuous_mass.tendsto μ
  exact (hc.mul hc).smul ht

private theorem supported_mass (μ : FM) (h : (μ : Measure ℝ) (Icc 0 1)ᶜ = 0) :
    (μ.mass : ℝ) = (μ : Measure ℝ).real (Icc 0 1) := by
  have he := measure_add_measure_compl (μ := (μ : Measure ℝ))
    (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  rw [h,add_zero] at he
  rw [measureReal_def,he,← FiniteMeasure.ennreal_mass]
  rfl

theorem dominates {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) {G : Filter (FiniteMeasure ℝ)}
    [G.NeBot] (hG : G ≤ 𝓝 μ) (h : ∀ᶠ (ν : FiniteMeasure ℝ) in G, Feasible (ν : Measure ℝ)) :
    volume.restrict (Icc (-1:ℝ) 1) ≤
      (μ : Measure ℝ).conv ((μ : Measure ℝ).map (fun x ↦ -x)) := by
  let ξ := volume.restrict (Icc (-1:ℝ) 1)
  have hlim : Tendsto corr G (𝓝 (corr μ)) := (tendsto_corr hm).tendsto.mono_left hG
  rw [← corr_eq]
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [hE.measure_eq_iSup_isCompact_of_ne_top (μ := ξ) (measure_ne_top _ _)]
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hcomp ↦ ?_
  have hmin : ∀ᶠ ν in G, ξ K ≤ (corr ν : Measure ℝ) K := by
    filter_upwards [h] with ν hν
    rw [corr_eq]
    exact hν.2 K
  exact (le_limsup_of_frequently_le hmin.frequently).trans
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim hcomp.isClosed).trans
      (measure_mono hK))

theorem attained : rulerConstant ∈ feasibleMasses := by
  have near (n : ℕ) : ∃ μ : FM, Feasible (μ : Measure ℝ) ∧
      (μ.mass:ℝ) < rulerConstant + 1 / (n+1:ℝ) := by
    obtain ⟨μ,hm,hf,hc⟩ := exists_nearby_feasible (show 0 < 1 / (n+1:ℝ) by positivity)
    let ν : FM := ⟨μ,hm⟩
    exact ⟨ν,hf,(supported_mass ν hf.1).trans_lt hc⟩
  choose v hv hb using near
  have low (n : ℕ) : rulerConstant ≤ ((v n).mass : ℝ) :=
    (rulerConstant_le_mass (v n) (hv n)).trans_eq (supported_mass _ (hv n).1).symm
  have ht : Tendsto (fun n => ((v n).mass:ℝ)) atTop (𝓝 rulerConstant) := by
    have hu := (tendsto_const_nhds (x := rulerConstant)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu low
      (fun n ↦ (hb n).le)
  let K := Icc (0:ℝ) 1
  let S := {μ : FM | μ.mass ≤ 4 ∧ μ Kᶜ = 0}
  have compact : IsCompact S := isCompact_setOfPred_finiteMeasure_le_of_isCompact 4 isCompact_Icc
  have hvS : Filter.map v atTop ≤ 𝓟 S := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in atTop, v n ∈ S
    refine Eventually.of_forall fun n ↦ ⟨?_,((v n).null_iff_toMeasure_null _).mpr (hv n).1⟩
    have hh : 1 / (n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact_mod_cast (show ((v n).mass:ℝ) ≤ 4 by linarith [hb n,coarse_bound])
  obtain ⟨μ,hμ,hcl⟩ := compact.exists_clusterPt hvS
  let G := 𝓝 μ ⊓ Filter.map v atTop
  have : G.NeBot := hcl
  have hG : G ≤ 𝓝 μ := inf_le_left
  have hG' : G ≤ Filter.map v atTop := inf_le_right
  have hm : (μ.mass:ℝ) = rulerConstant := by
    have hx : Tendsto (fun ν : FM ↦ (ν.mass:ℝ)) G (𝓝 rulerConstant) :=
      ((tendsto_map'_iff (f := fun ν : FM ↦ (ν.mass:ℝ)) (g := v)).mpr ht).mono_left hG'
    exact tendsto_nhds_unique
      ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto μ |>.mono_left hG) hx
  have hz : μ ≠ 0 := by
    intro he
    rw [he] at hm
    simp at hm
    linarith [one_le_rulerConstant]
  have hfeas : ∀ᶠ (ν : FM) in G, Feasible (ν : Measure ℝ) := by
    apply Eventually.filter_mono hG'
    exact eventually_map.mpr (Eventually.of_forall hv)
  have support := (μ.null_iff_toMeasure_null _).mp hμ.2
  exact ⟨μ,inferInstance,⟨support,dominates hz hG hfeas⟩,(supported_mass μ support).symm.trans hm⟩
end Ruler170.Compactness

namespace Erdos170
open SparseRulers.Reference

theorem erdos170.minimum : IsLeast feasibleMasses erdos170.answer := by
  rw [erdos170.answer,Ruler170.value_eq]
  refine ⟨Ruler170.Compactness.attained,?_⟩
  rintro _ ⟨μ,hm,hf,rfl⟩
  exact rulerConstant_le_mass μ hf

end Erdos170
#print axioms Erdos170.erdos170.minimum
