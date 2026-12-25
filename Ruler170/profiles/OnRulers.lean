module

public import Profiles.Specific
public import Profiles.Recovery
public import FormalConjectures.ErdosProblems.«170»

/-!
# Recovery in the precise finite model of Formal Conjectures

The laws pushed to any topological circle are limits of the normalized
discrete measures as well. No optimality assumption on the rulers is used.
-/
@[expose] public section
open Filter MeasureTheory SparseRulers SparseRulers.Profiles
open scoped Topology

namespace Erdos170
theorem recover (μ : FiniteMeasure ℝ) (hμ : Feasible (μ : Measure ℝ)) :
    ∃ (N : ℕ → ℕ) (A : ℕ → Finset ℕ), Tendsto N atTop atTop ∧
      (∀ i, 0 < N i ∧ A i ∈ PerfectRulersLengthN (N i)) ∧
      Tendsto (fun i ↦ empirical (N i) (A i)) atTop (𝓝 μ) ∧
      Tendsto (fun i ↦ ((A i).card:ℝ)^2 / N i) atTop (𝓝 ((μ.mass:ℝ)^2)) := by
  obtain ⟨N,A,hN,hA,hweak⟩ := realize μ hμ
  refine ⟨N,A,hN,fun i ↦ ⟨(hA i).1, (membership _ _).mpr ⟨(hA i).2,?_⟩⟩,hweak,?_⟩
  · obtain ⟨x,hx,_⟩ := (hA i).2.2 1 (by decide) (hA i).1
    exact ⟨x,hx⟩
  · have hm := FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hweak
    have hr := NNReal.continuous_coe.continuousAt.tendsto.comp hm
    apply (hr.pow 2).congr'
    exact Eventually.of_forall fun i ↦ by
      change ((empirical _ _).mass:ℝ)^2 = _
      rw [empirical_mass,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

end Erdos170
namespace Ruler170.Example
open Erdos170

theorem recovered :
    ∃ (N : ℕ → ℕ) (A : ℕ → Finset ℕ), Tendsto N atTop atTop ∧
      (∀ i, 0 < N i ∧ A i ∈ PerfectRulersLengthN (N i)) ∧
      Tendsto (fun i ↦ empirical (N i) (A i)) atTop (𝓝 law) ∧
      Tendsto (fun i ↦ ((A i).card:ℝ)^2 / N i) atTop
        (𝓝 (100026821798281/40960000000000 : ℝ)) := by
  have h := Erdos170.recover law admissible
  rw [law_mass,show (10001341/6400000:ℝ)^2=100026821798281/40960000000000 by norm_num] at h
  exact h

theorem normalized {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {π : ℝ → G} (hπ : Continuous π) {N : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hw : Tendsto (fun i ↦ empirical (N i) (A i)) atTop (𝓝 law)) :
    Tendsto (fun i ↦ (empirical (N i) (A i)).normalize.map π) atTop
      (𝓝 (law.normalize.map π)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (FiniteMeasure.tendsto_normalize_of_tendsto hw (finite_nonzero admissible)) hπ

end Ruler170.Example
#print axioms Erdos170.recover
#print axioms Ruler170.Example.recovered
#print axioms Ruler170.Example.normalized
