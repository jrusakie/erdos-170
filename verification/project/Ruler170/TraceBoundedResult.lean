module

public import Ruler170.TraceBoundedResponse
public import Ruler170.TreeEightResult

/-!
# One source before all variances and competitors

The plan depends on the rational boundary, the axes and a bounded
Borel input. The actual tests use the unique stationary boundary.
Only the geometric tests and the positive-variance lines remain on
the comparison side of this reduction.
-/

@[expose] public section
open Real MeasureTheory Set
open scoped Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Shares Ruler170.Stationary Ruler170.Enclose

theorem one_source (A : Axes) (Y : Test) :
    ∃ B : Source, ∀ {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w),
      B = S.boundedSource A Y := by
  have T := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := T.arc.solve
  refine ⟨S.boundedSource A Y,?_⟩
  intro a' b' h' w' S'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := T.arc.unique S S'
  rfl

def commonSource (A : Axes) (Y : Test) : Source := (one_source A Y).choose

theorem common_eq (A : Axes) (Y : Test) {a b : ℝ} {h w : ℝ → ℝ}
    (S : Solution a b h w) :
    commonSource A Y = S.boundedSource A Y := (one_source A Y).choose_spec S

theorem common_plan (A : Axes) (Y : Test) :
    (commonSource A Y).plan = referencePlan A (normalizeY b₀ Y) := by
  obtain ⟨a,b,h,w,S⟩ := verified_residuals.narrow.toTables.arc.solve
  rw [common_eq A Y S]
  rfl

theorem common_fixed (A : Axes) (Y : Test) : (commonSource A Y).FixedModel := by
  obtain ⟨a,b,h,w,S⟩ := verified_residuals.narrow.toTables.arc.solve
  rw [common_eq A Y S]
  exact S.bounded_fixed A Y

theorem common_positive {A : Axes} {Y : Test}
    (g : (referencePlan A (normalizeY b₀ Y)).LowGeometry)
    (f : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
      ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Affine.Line (commonSource A Y) p v) :
    Affine.PositiveProgram (commonSource A Y) :=
  ⟨by rw [common_plan]; exact g,common_fixed A Y,f⟩

end Ruler170.Wirtinger.Trace

namespace Erdos170
open Filter Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Borel Ruler170.Stationary Ruler170.Branches.Trees.RootArc

theorem erdos170.common_lower (n : Nine) (l : Localization.AfterLeft)
    {A : Axes} {Y : Test}
    (g : (referencePlan A (normalizeY b₀ Y)).LowGeometry)
    (f : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
      ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Affine.Line (commonSource A Y) p v) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.eight_lower n l (common_positive g f)

theorem erdos170.common_value (n : Nine) (l : Localization.AfterLeft)
    {A : Axes} {Y : Test}
    (g : (referencePlan A (normalizeY b₀ Y)).LowGeometry)
    (f : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
      ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Affine.Line (commonSource A Y) p v) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.common_lower n l g f)

end Erdos170
open Ruler170.Wirtinger.Trace Erdos170
#check @common_fixed
#check @erdos170.common_lower
#check @erdos170.common_value
#print axioms common_fixed
#print axioms common_positive
#print axioms erdos170.common_lower
#print axioms erdos170.common_value
