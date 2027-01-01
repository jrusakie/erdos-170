module

public import Ruler170.TraceTailBound

/-! Una pareja exacta antes de elegir ejes y tabla. La tabla no entra en las familias. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Shares Ruler170.Stationary Ruler170.Enclose
open Ruler170.Stationary.Solution

theorem exact_pair_exists :
    ∃ Z : Test × Test, ∀ {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)
      (P : Variation a b h p), Z = (S.extension,S.answerY P) := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨p,P⟩ := (E.variation S.1).exists
  refine ⟨(S.extension,S.answerY P),?_⟩
  intro a' b' h' w' p' S' P'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := E.arc.unique S S'
  obtain rfl := (E.variation S.1).unique P P'
  rfl

def exactPair : Test × Test := exact_pair_exists.choose

def exactSource (A : Axes) (Z : Test) : Source :=
  ⟨referencePlan A Z,A,exactPair.1,exactPair.2⟩

theorem exactSource_eq (A : Axes) (Z : Test) {a b : ℝ} {h w p : ℝ → ℝ}
    (S : Solution a b h w) (P : Variation a b h p) :
    exactSource A Z = S.fixedSource A (S.answerY P) Z := by
  rw [exactSource,exactPair,exact_pair_exists.choose_spec S P]
  rfl

structure ResponseData (Z : Test) : Prop where
  piece : Piece b₀ Z.val
  boxes : TrialBoxes Z.val
  residual : ∀ t ∈ Icc b₀ 1, |adj a₀ Exact.Short.seed.val Z.val t -
    dual.val t - symm dual.val slope.val t| ≤ 2e-14

theorem ResponseData.core {Z : Test} (d : ResponseData Z) : TrialCore Z.val :=
  ⟨d.piece,d.boxes.height d.piece,d.residual⟩

theorem ResponseData.static {Z : Test} (d : ResponseData Z) (A : Axes) :
    (exactSource A Z).FixedModel := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨p,P⟩ := (E.variation S.1).exists
  rw [exactSource_eq A Z S P]
  exact S.fixed_model (S.answerY_bounds P d.core d.boxes) (S.answerY_table P d.core) A

/-- El campo plan no interviene en la ley ni en las condiciones escalares. -/
theorem move_reference {A A' : Axes} {Z Z' : Test} {u : Affine.Front}
    (d : Affine.Domain (exactSource A Z) u) : Affine.Domain (exactSource A' Z') u :=
  ⟨d.stationary,d.variation,d.first,d.second,d.A,d.gap,d.total,d.shift,d.limits,
    d.law,d.even,d.mass,d.support,d.moment⟩

theorem exact_equation {A : Axes} {Z : Test} {u : Affine.Front}
    (d : Affine.Domain (exactSource A Z) u) : Affine.AtZero.Equation u := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  rw [exactSource_eq A Z S P] at d
  exact S.answerY_equation P d

def ExactFamilies (A : Axes) : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.0000163, ∃ (k : Tilt) (q : Profiles k), q.Admissible v ∧
    ∀ u : Affine.Front, Affine.Domain (exactSource A exactPair.2) u →
      Affine.AtZero.Equation u → u.V = v → Affine.Windows u q A ∧ Affine.Certificate u q

theorem ExactFamilies.program {A : Axes} (f : ExactFamilies A) {Z : Test}
    (d : ResponseData Z) (g : (referencePlan A Z).LowGeometry) :
    Affine.PositiveProgram (exactSource A Z) := by
  refine ⟨g,d.static A,?_⟩
  intro v hv
  obtain ⟨k,q,a,e⟩ := f v hv
  exact ⟨k,q,a,fun u t ↦ e u (move_reference t) (exact_equation t)⟩

end Ruler170.Wirtinger.Trace

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Borel Ruler170.Branches.Trees.RootArc

variable (l : Localization.AfterLeft) {A : Axes} {Z : Test} (d : ResponseData Z)
    (g : (referencePlan A Z).LowGeometry) (f : ExactFamilies A)
include l d g f

theorem erdos170.exact_lower :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.eight_lower nine l (f.program d g)

theorem erdos170.exact_value :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.exact_lower l d g f)

end Erdos170
open Ruler170.Wirtinger.Trace Erdos170
#check @ResponseData.static
#check @exact_equation
#print ExactFamilies
#check @erdos170.exact_lower
#check @erdos170.exact_value
#print axioms ResponseData.static
#print axioms exact_equation
#print axioms erdos170.exact_lower
#print axioms erdos170.exact_value
