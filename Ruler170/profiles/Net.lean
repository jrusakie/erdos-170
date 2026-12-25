module

public import Profiles.Observed
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A net of actual rulers testing all continuous functions with values in [0,1]
-/
@[expose] public section
open Filter MeasureTheory
open scoped Topology Classical
namespace SparseRulers.Profiles

abbrev ChoiceIndex := Finset Test × ℕ
noncomputable def tol (i : ChoiceIndex) := 1/((i.2:ℝ)+1)

theorem tol_limit : Tendsto tol atTop (𝓝 0) := by
  have far : Tendsto (fun i : ChoiceIndex ↦ i.2) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop ((∅,n) : ChoiceIndex)] with i hi
    exact hi.2
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp far

theorem flip_eval (N : ℕ) (A : Finset ℕ) (f : Test) :
    eval N A f.flip = eval N A one - eval N A f := by
  simp only [eval, Test.flip, one,Finset.sum_sub_distrib,sub_div]

theorem test_net (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Feasible μ) :
    ∃ (N : ChoiceIndex → ℕ) (A : ChoiceIndex → Finset ℕ), Tendsto N atTop atTop ∧
      (∀ i, 0 < N i ∧ IsRuler (N i) (A i)) ∧
      ∀ f : Test, Tendsto (fun i ↦ eval (N i) (A i) f) atTop (𝓝 (∫ x, f.fn x ∂μ)) := by
  have choice (i : ChoiceIndex) := finite_observation μ hμ i.1
    (by unfold tol; positivity : 0 < tol i) i.2
  choose N hN A hA using choice
  have hfar : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop ((∅,n) : ChoiceIndex)] with i hi
    exact hi.2.trans (hN i).le
  refine ⟨N,A,hfar,fun i ↦ ⟨Nat.zero_lt_of_lt (hN i),(hA i).1⟩,fun f ↦ ?_⟩
  let I := ∫ x, f.fn x ∂μ
  let M := μ.real (Set.Icc 0 1)
  have he : (∫ x, f.flip.fn x ∂μ) = M-I := by
    simp only [Test.flip,I,M]
    rw [integral_sub (integrable_const _) (f.integrable μ),integral_const,
      smul_eq_mul,mul_one,show μ.real (Set.Icc 0 1) = μ.real Set.univ from
        congrArg ENNReal.toReal (measure_of_measure_compl_eq_zero hμ.1)]
  have lo : Tendsto (fun i ↦ I-tol i) atTop (𝓝 I) := by
    simpa using (tendsto_const_nhds (x:=I)).sub tol_limit
  have hi : Tendsto (fun i ↦ I+tol i+tol i) atTop (𝓝 I) := by
    simpa using ((tendsto_const_nhds (x:=I)).add tol_limit).add tol_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop (({f},0) : ChoiceIndex)] with i h
    exact (hA i).2.2 f (h.1 (Finset.mem_singleton_self _))
  · filter_upwards [eventually_ge_atTop (({f.flip},0) : ChoiceIndex)] with i h
    have hu := (hA i).2.2 f.flip (h.1 (Finset.mem_singleton_self _))
    rw [he,flip_eval] at hu
    have ha : eval (N i) (A i) one ≤ M+tol i := (hA i).2.1
    linarith only [hu,ha]

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.test_net
