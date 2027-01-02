module

public import Ruler170.LegModerate
import all Ruler170.DriftTransport

/-! Tras las cinco franjas de Legendre quedan la localización y las varianzas pequeñas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.small_lower (l : AtFive Short.answer) (g : FinitePoly.SmallFamily) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.filter_lower l (Filtration.filters (FinitePoly.combine g))

theorem erdos170.small_value (l : AtFive Short.answer) (g : FinitePoly.SmallFamily) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.filter_value l (Filtration.filters (FinitePoly.combine g))

end Erdos170
open Erdos170 Ruler170.FinitePoly
#print SmallFamily
#check @erdos170.small_lower
#check @erdos170.small_value
#print axioms erdos170.small_lower
#print axioms erdos170.small_value
