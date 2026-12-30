module

public import Ruler170.TinyFamily
public import Ruler170.FilterSmallResult
import all Ruler170.DriftTransport

/-! Comparación local incondicional. La única premisa restante para el límite es la localización. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Localization.Drift
open Ruler170.Affine.Spill

theorem local_exclusion : Exclusion :=
  Reserve.exclusion (Reserve.of_filters FinitePoly.Tiny.all_filters)

end Ruler170.Localization.Drift

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Localization.Drift

theorem erdos170.marked_lower (l : AtFive Short.answer) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.five_lower l local_exclusion

theorem erdos170.marked_value (l : AtFive Short.answer) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.five_value l local_exclusion

end Erdos170
open Erdos170 Ruler170.Localization.Drift
#print Exclusion
#print AtFive
#print Five
#print Marked
#check @local_exclusion
#check @erdos170.marked_lower
#check @erdos170.marked_value
#print axioms local_exclusion
#print axioms erdos170.marked_lower
#print axioms erdos170.marked_value
