module

public import Ruler170.TraceAxisResult
public import Ruler170.ResponseBoxes
public import Ruler170.JetYResidual

/-! Una tabla y unos ejes concretos, elegidos antes de la varianza y del competidor. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Shares Ruler170.Stationary Ruler170.Enclose
open Ruler170.Stationary.Solution

def chosenTable : Test := ⟨yData.val,y_piece.meas,y_piece.bdd⟩

theorem chosen_table : ResponseData chosenTable := ⟨y_piece,y_boxes,Jets.response_residual⟩

theorem chosen_close {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)
    (P : Variation a b h p) (t : ℝ) (ht : t ∈ Icc b 1) :
    |(S.answerY P).val t - chosenTable.val (max b₀ t)| ≤ 1e-13 :=
  S.answerY_close P chosen_table.core t ht

theorem exact_table : ResponseTable exactPair.2 chosenTable := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨p,P⟩ := (E.variation S.1).exists
  rw [exactPair,exact_pair_exists.choose_spec S P]
  exact S.answerY_table P chosen_table.core

theorem chosen_model (A : Axes) : (exactSource A chosenTable).FixedModel :=
  chosen_table.static A

end Ruler170.Wirtinger.Trace

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Wirtinger.Trace.IntegerAxes

variable (l : Localization.AfterLeft) {J : (plan chosenTable).JetData} (h : J.Bounds)
    (tests : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (f : ExactFamilies chosen)
include l h tests f

theorem erdos170.chosen_lower :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.axes_lower l chosen_table h tests f

theorem erdos170.chosen_value :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.chosen_lower l h tests f)

end Erdos170
open Ruler170.Wirtinger.Trace Erdos170
#check @chosen_table
#check @chosen_model
#check @erdos170.chosen_lower
#check @erdos170.chosen_value
#print axioms chosen_table
#print axioms chosen_close
#print axioms exact_table
#print axioms chosen_model
#print axioms erdos170.chosen_lower
#print axioms erdos170.chosen_value
