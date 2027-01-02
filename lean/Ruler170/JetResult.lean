module

public import Ruler170.JetEdge
public import Ruler170.JetPResidual
public import Ruler170.JetFormWeight
public import Ruler170.ResidualResult

/-!
# A selected feasible mass and the remaining global comparison

All nine trial estimates are closed here. The criterion for the value
alone is separate from the classification of the minimizing measures.
-/

@[expose] public section
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section

namespace Ruler170.Enclose

theorem verified_residuals : Residuals := {
  first := Jets.h_first
  transpose := Jets.v_transpose
  tangent := Jets.p_tangent
  edge := Jets.v_edge
  left_h := Jets.h_left
  left_v := Jets.v_left
  left_p := Jets.p_left
  before := Jets.h_before
  weight := Jets.form_weight
}

end Ruler170.Enclose

namespace Erdos170
open Ruler170.Stationary Ruler170.PolynomialTrial Ruler170.Exact
open Ruler170.Profile

/-- Selection, evaluation and feasibility of the stationary mass. -/
theorem erdos170.candidate :
    erdos170.answer ≤ Short.answer ∧
    (∀ n : ℕ, |(Short.value n:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
    (∀ n, -1 ≤ Short.bit n ∧ Short.bit n ≤ 1) ∧
    HasSum (fun n ↦ (Short.term n:ℝ)) (Short.answer - 2) ∧
    |Short.answer-printed| < 3.2e-43 ∧ |Short.answer^2-printedSq| < 1.3e-42 ∧
    (∃! c, Value c) ∧
    ∃ a b h w, Solution a b h w ∧ Short.answer = mass a h ∧
      IsFiniteMeasure (measure a h) ∧ SparseRulers.Feasible (measure a h) ∧
      (measure a h).real (Icc 0 1) = Short.answer :=
  erdos170.from_residuals Ruler170.Enclose.verified_residuals

/-- The window equations select the mass independently of the minimum. -/
theorem erdos170.candidate_value (c : ℝ) : Value c ↔ c = Short.answer := by
  obtain ⟨_,_,_,_,_,_,U,a,b,h,w,s,e,_⟩ := erdos170.candidate
  have H : Value Short.answer := ⟨a,b,h,w,s,e⟩
  exact ⟨fun p ↦ U.unique p H, fun e ↦ e.symm ▸ H⟩

theorem erdos170.candidate_integral {a b : ℝ} {h w : ℝ → ℝ} (s : Solution a b h w) :
    Short.answer = a + ∫ t in Icc b 1, h t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ((erdos170.candidate_value (mass a h)).mp ⟨a,b,h,w,s,rfl⟩).symm
  exact s.1.off

/-- The lower bound alone suffices, even without rigidity at equality. -/
theorem erdos170.candidate_limit_iff :
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ↔
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        Short.answer ≤ μ.real (Icc 0 1) := by
  constructor
  · intro l μ fin hμ
    rw [← tendsto_nhds_unique erdos170 l]
    exact erdos170.minimum.2 ⟨μ,fin,hμ,rfl⟩
  intro low
  obtain ⟨μ,fin,hμ,e⟩ := erdos170.minimum.1
  have eq : erdos170.answer = Short.answer :=
    le_antisymm erdos170.candidate.1 ((low μ fin hμ).trans_eq e)
  rw [← eq]
  exact erdos170

/-- The two remaining certificates also give the full equality case. -/
theorem erdos170.comparison (trees : Ruler170.Branches.Trees.Programs)
    {B : Ruler170.Wirtinger.Trace.Source} (costs : Ruler170.Affine.Sufficient B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    (∀ n : ℕ, |(Short.value n:ℝ) - erdos170.answer| < (1/2:ℝ)^n) ∧
    (∃! c, Value c) ∧
    ∃ a b h w, Solution a b h w ∧ Short.answer = mass a h ∧
      IsFiniteMeasure (measure a h) ∧ SparseRulers.Feasible (measure a h) ∧
      (measure a h).real (Icc 0 1) = Short.answer ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        erdos170.answer ≤ μ.real (Icc 0 1) ∧
        (μ.real (Icc 0 1) = erdos170.answer ↔
         μ = measure a h ∨ μ = Ruler170.Reduction.reflect (measure a h)) :=
  erdos170.optimality Ruler170.Enclose.verified_residuals trees costs

end Erdos170

#check @Erdos170.minimum_eq
#check @Erdos170.at_zero
#check @Erdos170.erdos170
#check @Erdos170.erdos170.minimum
#check @Ruler170.Enclose.verified_residuals
#check @Erdos170.erdos170.from_residuals
#check @Erdos170.erdos170.candidate
#check @Erdos170.erdos170.candidate_value
#check @Erdos170.erdos170.candidate_integral
#check @Erdos170.erdos170.candidate_limit_iff
#check @Erdos170.erdos170.optimality
#check @Erdos170.erdos170.comparison
#print axioms Ruler170.Enclose.verified_residuals
#print axioms Erdos170.erdos170.candidate
#print axioms Erdos170.erdos170.candidate_value
#print axioms Erdos170.erdos170.candidate_integral
#print axioms Erdos170.erdos170.candidate_limit_iff
#print axioms Erdos170.erdos170.comparison
