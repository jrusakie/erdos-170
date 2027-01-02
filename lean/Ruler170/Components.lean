module

public import Ruler170.Attainment
public import Ruler170.AffineSufficient

/-!
# A global conclusion from reference and initial-interval tests

Admissibility of any solution holds with no numerical input.
The second theorem isolates the remaining hypotheses. Its conclusion
quantifies over all finite positive measures, including singular ones.
-/

@[expose] public section
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section

namespace Erdos170
open Ruler170.Stationary Ruler170.PolynomialTrial Ruler170.Exact
open Ruler170.Profile

theorem erdos170.admissible {a b : ℝ} {h w : ℝ → ℝ} (s : Solution a b h w) :
    IsFiniteMeasure (measure a h) ∧ SparseRulers.Feasible (measure a h) ∧
    (measure a h).real (Icc 0 1) = mass a h ∧ erdos170.answer ≤ mass a h := by
  have P := s.1.profile
  have W := Ruler170.Profile.window s.1.atom (axis_bounds s.1.start).1
  exact ⟨P.finite,P.feasible W,P.mass,erdos170.upper_of_profile P W⟩

theorem erdos170.by_components {d : Main} (checks : d.Core)
    (identity : d.h = Short.seed.toSpline) (trees : Ruler170.Branches.Trees.Programs)
    {B : Ruler170.Wirtinger.Trace.Source} (costs : Ruler170.Affine.Sufficient B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    (∀ n : ℕ, |(Short.value n:ℝ) - erdos170.answer| < (1/2:ℝ)^n) ∧
    (∃! c, Value c) ∧
    ∃ a b h w, Solution a b h w ∧ Short.answer = mass a h ∧
      IsFiniteMeasure (measure a h) ∧ SparseRulers.Feasible (measure a h) ∧
      (measure a h).real (Icc 0 1) = Short.answer ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        Short.answer ≤ μ.real (Icc 0 1) ∧
        (μ.real (Icc 0 1) = Short.answer ↔
         μ = measure a h ∨ μ = Ruler170.Reduction.reflect (measure a h)) := by
  have T := (Short.narrow checks identity).toTables
  have blocks := (costs.blocks T.arc).full
  obtain ⟨eq,lim,eff,_⟩ := erdos170.tree_value checks identity trees blocks
  obtain ⟨a,b,f,w,s,H⟩ := T.select.1
  have upper := T.arc.enclosure.2.1
  have result := Ruler170.Borel.pointwise_local T (fun _ _ hf hc ↦ trees.locate hf hc)
    blocks _ _ _ _ s
  rw [H] at upper
  obtain ⟨_,_,G⟩ := erdos170.from_certificates s.1.profile s.1.atom
    (axis_bounds s.1.start).1 upper result
  have A := erdos170.admissible s
  have e := (Short.answer_eq checks identity).trans H
  refine ⟨eq,lim,eff,T.arc.value_unique,a,b,f,w,s,e,A.1,A.2.1,A.2.2.1.trans e.symm,?_⟩
  rw [e]
  exact G

end Erdos170
#print axioms Erdos170.erdos170.admissible
#print axioms Erdos170.erdos170.by_components
