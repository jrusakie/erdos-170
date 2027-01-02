module

public import Ruler170.WeightRule
public import Ruler170.FocusQuestion

/-! Specialization of the finite formula using four closed facts of the main proof. -/

@[expose] public section
open Real Filter
open scoped Topology
namespace Ruler170.Weights
open Exact

theorem determination : Evaluation Question.F Short.answer :=
  rule Question.F Short.answer
    @Erdos170.erdos170.restricted_lower
    @Short.selected
    @Stationary.Solution.h_top
    @Question.erdos170

theorem limit :
    Tendsto (fun n => Question.F n / √n) atTop (𝓝 answer) :=
  determination.limit

theorem elementary (x : ℝ) :
    Tendsto (fun n => Question.F n / √n) atTop (𝓝 x) ↔
      ∀ n : ℕ, |(simple n:ℝ) - x| < (1/2:ℝ)^n :=
  determination.elementary x

theorem integer_criterion (x : ℝ) :
    Tendsto (fun n => Question.F n / √n) atTop (𝓝 x) ↔
      ∀ m : ℕ, 0 < m → 5*(minimum m:ℝ) - 13*m < 5*x*m^2 ∧ x*m^2 ≤ minimum m :=
  determination.criterion x

end Ruler170.Weights

#print Ruler170.Weights.determination
#check @Ruler170.Weights.limit
#check @Ruler170.Weights.elementary
#check @Ruler170.Weights.integer_criterion
#print axioms Ruler170.Weights.determination
#print axioms Ruler170.Weights.limit
#print axioms Ruler170.Weights.elementary
#print axioms Ruler170.Weights.integer_criterion
