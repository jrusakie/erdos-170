module

public import Ruler170.Components
public import Ruler170.EncloseDigits

/-!
# From the fixed correlations to the full value, without any sample hypotheses

The three groups of assumptions are visible in the statement. In particular
the geometric and localization tests occur only in the lower bound.
-/

@[expose] public section
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section

namespace Erdos170
open Ruler170.Stationary Ruler170.PolynomialTrial Ruler170.Exact
open Ruler170.Profile

theorem erdos170.mesh :
    Mesh.Tests Short.seed.val ∧ |mass a₀ Short.seed.val - centre| ≤ 2e-45 :=
  ⟨Ruler170.Lanes.tests,Ruler170.Enclose.h_mass⟩

variable (R : Ruler170.Enclose.Residuals)
include R

theorem erdos170.from_residuals :
    erdos170.answer ≤ Short.answer ∧
    (∀ n : ℕ, |(Short.value n:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
    (∀ n, -1 ≤ Short.bit n ∧ Short.bit n ≤ 1) ∧
    HasSum (fun n ↦ (Short.term n:ℝ)) (Short.answer - 2) ∧
    |Short.answer-printed| < 3.2e-43 ∧ |Short.answer^2-printedSq| < 1.3e-42 ∧
    (∃! c, Value c) ∧
    ∃ a b h w, Solution a b h w ∧ Short.answer = mass a h ∧
      IsFiniteMeasure (measure a h) ∧ SparseRulers.Feasible (measure a h) ∧
      (measure a h).real (Icc 0 1) = Short.answer := by
  have C := R.narrow
  have T := C.toTables
  rw [R.answer_eq]
  obtain ⟨a,b,h,w,S,H⟩ := T.select.1
  have A := erdos170.admissible S
  refine ⟨erdos170.equation_upper T,R.accuracy,?_,?_,T.arc.enclosure.2.2.1,
    T.arc.enclosure.2.2.2,T.arc.value_unique,a,b,h,w,S,H,A.1,A.2.1,A.2.2.1.trans H.symm⟩
  · simp_rw [R.bit_eq]
    exact C.ternary
  simp_rw [R.term_eq]
  exact C.series

theorem erdos170.optimality (trees : Ruler170.Branches.Trees.Programs)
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
         μ = measure a h ∨ μ = Ruler170.Reduction.reflect (measure a h)) := by
  have T := R.narrow.toTables
  have blocks := (costs.blocks T.arc).full
  obtain ⟨a,b,f,w,s,H⟩ := T.select.1
  have upper := T.arc.enclosure.2.1
  have result := Ruler170.Borel.pointwise_local T (fun _ _ hf hc ↦ trees.locate hf hc)
    blocks _ _ _ _ s
  rw [H] at upper
  obtain ⟨eq,lim,G⟩ := erdos170.from_certificates s.1.profile s.1.atom
    (axis_bounds s.1.start).1 upper result
  change erdos170.answer = mass a f at eq
  have A := erdos170.admissible s
  have e := R.answer_eq.trans H
  refine ⟨eq.trans e.symm,?_,?_,T.arc.value_unique,a,b,f,w,s,e,A.1,A.2.1,A.2.2.1.trans e.symm,?_⟩
  · rw [e]
    exact lim
  · rw [eq,← H]
    exact R.accuracy
  rw [eq]
  exact G

end Erdos170
#print axioms Erdos170.erdos170.mesh
#print axioms Erdos170.erdos170.from_residuals
#print axioms Erdos170.erdos170.optimality
