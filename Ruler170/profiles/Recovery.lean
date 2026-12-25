module

public import Profiles.Empirical
public import AllSpans
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Every feasible measure is the weak limit of genuine restricted rulers
-/
@[expose] public section
open Filter MeasureTheory
open scoped Topology Classical
namespace SparseRulers.Profiles

theorem finite_nonzero {μ : FiniteMeasure ℝ} (hμ : Feasible (μ : Measure ℝ)) : μ ≠ 0 := by
  rintro rfl
  have hh := hμ.2 Set.univ
  norm_num [Measure.restrict_apply_univ,Real.volume_Icc] at hh

theorem realize (μ : FiniteMeasure ℝ) (hμ : Feasible (μ : Measure ℝ)) :
    ∃ (N : ℕ → ℕ) (A : ℕ → Finset ℕ), Tendsto N atTop atTop ∧
      (∀ i, 0 < N i ∧ IsRuler (N i) (A i)) ∧
      Tendsto (fun i ↦ empirical (N i) (A i)) atTop (𝓝 μ) := by
  obtain ⟨N,A,hN,hA,hnet⟩ := weak_net μ hμ
  let m i := empirical (N i) (A i)
  have hn := (FiniteMeasure.tendsto_normalize_iff_tendsto
    (μs:=m) (finite_nonzero hμ)).mpr hnet
  let L : Filter ChoiceIndex :=
    comap N atTop ⊓ (comap (fun i ↦ (m i).normalize) (𝓝 μ.normalize) ⊓
                     comap (fun i ↦ (m i).mass) (𝓝 μ.mass))
  have hl : (atTop : Filter ChoiceIndex) ≤ L := le_inf
    (map_le_iff_le_comap.mp hN) (le_inf (map_le_iff_le_comap.mp hn.1)
     (map_le_iff_le_comap.mp hn.2))
  have : NeBot L := neBot_of_le hl
  have : IsCountablyGenerated L := by unfold L; infer_instance
  obtain ⟨θ,hθ⟩ := exists_seq_tendsto L
  obtain ⟨hfar,hboth⟩ := tendsto_inf.mp hθ
  obtain ⟨hprob,hmass⟩ := tendsto_inf.mp hboth
  refine ⟨N ∘ θ,A ∘ θ,tendsto_comap_iff.mp hfar,fun i ↦ hA (θ i),?_⟩
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto (finite_nonzero hμ)).mp
  exact ⟨tendsto_comap_iff.mp hprob,tendsto_comap_iff.mp hmass⟩

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.realize
