module

public import Profiles.EverySpan
public import Profiles.Necessary

/-!
# An exact characterization of the asymptotic shapes of restricted rulers

The quantifier over n includes n = 0. No condition is imposed on the
particular optimal rulers chosen by any algorithm.
-/
@[expose] public section
open Filter MeasureTheory SparseRulers SparseRulers.Profiles
open scoped Topology
namespace Erdos170

theorem profiles (μ : FiniteMeasure ℝ) :
    Feasible (μ : Measure ℝ) ↔
      ∃ A : ℕ → Finset ℕ, (∀ n, A n ∈ PerfectRulersLengthN n) ∧
        Tendsto (fun n ↦ empirical n (A n)) atTop (𝓝 μ) := by
  constructor
  · intro hm
    obtain ⟨A,hA,h⟩ := all_spans μ hm
    exact ⟨A,fun n ↦ (membership _ _).mpr (hA n),h⟩
  · rintro ⟨A,hA,h⟩
    have far : Tendsto (fun n : ℕ ↦ n+1) atTop atTop := tendsto_add_atTop_nat 1
    exact necessary (A:=fun n ↦ A (n+1)) far
      (fun i ↦ ⟨Nat.succ_pos _,((membership _ _).mp (hA _)).1⟩) (h.comp far)

theorem mass_limit {μ : FiniteMeasure ℝ} {A : ℕ → Finset ℕ}
    (hw : Tendsto (fun n ↦ empirical n (A n)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ ((A n).card:ℝ)/Real.sqrt n) atTop (𝓝 (μ.mass:ℝ)) := by
  have hh := avg_limit hw one
  simpa only [one_avg,wt,empirical_mass] using hh

theorem optimal_shapes (μ : FiniteMeasure ℝ) :
    (Feasible (μ : Measure ℝ) ∧ (μ.mass:ℝ) = erdos170.answer) ↔
      ∃ A : ℕ → Finset ℕ, (∀ n, A n ∈ PerfectRulersLengthN n) ∧
        Tendsto (fun n ↦ empirical n (A n)) atTop (𝓝 μ) ∧
        Tendsto (fun n ↦ ((A n).card - (F n:ℝ))/Real.sqrt n) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hm,hc⟩
    obtain ⟨A,hA,hw⟩ := (profiles μ).mp hm
    refine ⟨A,hA,hw,?_⟩
    simpa only [hc,sub_div,sub_self] using (mass_limit hw).sub erdos170
  · rintro ⟨A,hA,hw,hc⟩
    refine ⟨(profiles μ).mpr ⟨A,hA,hw⟩,?_⟩
    apply sub_eq_zero.mp
    simp only [sub_div] at hc
    exact tendsto_nhds_unique ((mass_limit hw).sub erdos170) hc

end Erdos170
#print axioms Erdos170.profiles
#print axioms Erdos170.optimal_shapes
