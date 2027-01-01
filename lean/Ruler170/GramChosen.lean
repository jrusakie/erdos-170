module

public import Ruler170.GramLowSign
public import Ruler170.GramHighSign
public import Ruler170.DriftEqual

/-! Dos formas verificadas con el mismo par de ejes y la misma fuente para toda varianza. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Gram.Digits.Octets

theorem signs : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r) := by
  intro r hr
  rcases (show r = -0.0048 ∨ r = 0.0071 from hr) with h|h
  · rw [h]; exact Low.upper
  rw [h]; exact High.upper

end Ruler170.Wirtinger.Trace.IntegerAxes

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.IntegerAxes Ruler170.Localization.Drift

theorem erdos170.chosen_comparison (f : Affine.ValueFamilies chosen) : Compare :=
  erdos170.compare_joint signs Panels.chosen_bounds f

theorem erdos170.octet_lower (l : AtMass Short.answer) (f : Affine.ValueFamilies chosen) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.fixed_mass_lower l (erdos170.chosen_comparison f)

theorem erdos170.octet_value (l : AtMass Short.answer) (f : Affine.ValueFamilies chosen) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.fixed_mass_value l signs f

end Erdos170

open Erdos170 Ruler170.Wirtinger.Trace.IntegerAxes
#check @signs
#check @erdos170.chosen_comparison
#check @erdos170.octet_lower
#check @erdos170.octet_value
#print axioms signs
#print axioms erdos170.chosen_comparison
#print axioms erdos170.octet_lower
#print axioms erdos170.octet_value
