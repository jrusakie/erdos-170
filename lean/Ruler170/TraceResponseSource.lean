module

public import Ruler170.TraceResponseExact
public import Ruler170.AffineResponse
public import Ruler170.TreeTurnResult

/-! Carga de la variación, cancelación puntual y fuente común antes de las varianzas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)
open Ruler170.Wirtinger.Trace Ruler170.Shares

variable (P : Variation a b h p)

def responseLoad : Test := S.extension + right (signed p P.piece.integrable) S.extension

def answerY : Test := (S.unique_response (S.responseLoad P)).exists.choose

theorem answerY_ok : S.Responds (S.responseLoad P) (S.answerY P) :=
  (S.unique_response (S.responseLoad P)).exists.choose_spec

theorem responseLoad_eval (x : ℝ) :
    (S.responseLoad P).val x = S.extension.val x + ∫ y, p y * S.extension.val (x-y) := by
  let T : Test := ⟨p,P.piece.meas,P.piece.bdd⟩
  exact congrArg (S.extension.val x + ·)
    (Affine.AtZero.low_eval (f := T) P.piece.integrable S.extension x)

theorem answerY_equation {A : Axes} {Z : Test} {u : Affine.Front}
    (d : Affine.Domain (S.fixedSource A (S.answerY P) Z) u) : Affine.AtZero.Equation u := by
  have T := verified_residuals.narrow.toTables
  obtain ⟨w',sol⟩ := d.stationary
  obtain ⟨rfl,rfl,rfl,rfl⟩ := T.arc.unique S sol
  have vp := (T.variation S.1).unique P d.variation
  subst p
  intro x hx
  rw [d.first,d.second]
  exact (S.answerY_ok P).eqn x ⟨hx.1,hx.2.trans (by norm_num)⟩

theorem answerY_line {A : Axes} {Z : Test} {v : ℝ} {k : Tilt} {q : Profiles k}
    (f : ∀ u, Affine.Domain (S.fixedSource A (S.answerY P) Z) u →
      Affine.AtZero.Equation u → u.V = v → Affine.Windows u q A ∧ Affine.Certificate u q) :
    Affine.Line (S.fixedSource A (S.answerY P) Z) q v := by
  intro u d e
  exact f u d (S.answerY_equation P d) e

end Ruler170.Stationary.Solution

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Borel Ruler170.Stationary Ruler170.Branches.Trees.RootArc

variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h p)
    {A : Axes} {Z : Test}
    (l : Localization.AfterLeft)
    (u : ResponseBounds b (S.answerY P)) (z : ResponseTable (S.answerY P) Z)
    (g : (referencePlan A Z).LowGeometry)
    (f : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
      ∃ (k : Tilt) (q : Profiles k), q.Admissible v ∧
        Affine.Line (S.fixedSource A (S.answerY P) Z) q v)
include l u z g f

theorem erdos170.response_lower :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.eight_lower nine l (B := S.fixedSource A (S.answerY P) Z)
    ⟨g,S.fixed_model u z A,f⟩

theorem erdos170.response_value :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.response_lower S P l u z g f)

end Erdos170
open Ruler170.Stationary.Solution Erdos170
#check @answerY_equation
#check @answerY_line
#check @erdos170.response_lower
#check @erdos170.response_value
#print axioms responseLoad_eval
#print axioms answerY_equation
#print axioms answerY_line
#print axioms erdos170.response_lower
#print axioms erdos170.response_value
