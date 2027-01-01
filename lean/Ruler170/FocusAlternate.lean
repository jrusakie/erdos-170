module

public import Ruler170.CylinderStrict
public import Ruler170.DriftComplete

/-!
# A second lower bound, by rigidity

A strict improvement would yield a measure at the selected mass with a
positive atom at the midpoint. Neither orientation has such an atom.
The counterexamples to dropping the reflected branch and to increasing
the proposed bound use only the selected solution.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Stationary Ruler170.Reduction

theorem erdos170.distinct_profiles {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) :
    Profile.measure a h ≠ reflect (Profile.measure a h) := by
  intro e
  have E := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) e
  change (Profile.measure a h).real {0} = (reflect (Profile.measure a h)).real {0} at E
  rw [Cylinder.mirror_atom,Cylinder.atomic S.1.atom_pos,ite_eq_left rfl,
    Cylinder.atomic S.1.atom_pos,ite_eq_right one_ne_zero] at E
  exact S.1.atom_pos.ne' E

theorem erdos170.mirror_counterexample {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ SparseRulers.Feasible μ ∧
      μ.real (Icc 0 1) = Short.answer ∧ μ ≠ Profile.measure a h := by
  have P := S.1.profile
  have : IsFiniteMeasure (Profile.measure a h) := P.finite
  have H := P.feasible (Profile.window S.1.atom (axis_bounds S.1.start).1)
  exact ⟨reflect (Profile.measure a h),inferInstance,reflect_feasible H,
    (mass_reflect _).trans (P.mass.trans (Short.solution_mass S)),
    (erdos170.distinct_profiles S).symm⟩

theorem erdos170.no_increase {c : ℝ} (hc : Short.answer < c) :
    ¬ ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        c ≤ μ.real (Icc 0 1) := by
  obtain ⟨a,b,h,w,S,_⟩ := Short.selected
  obtain ⟨μ,i,f,m,_⟩ := erdos170.mirror_counterexample S
  exact fun H ↦ hc.not_ge ((H μ i f).trans_eq m)

theorem erdos170.midpoint (μ : Measure ℝ) :
    (reflect μ).real {1/2} = μ.real {1/2} := by
  rw [reflect,measureReal_def,measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_singleton (1/2:ℝ))]
  congr 2
  ext x
  change 1 - x = 1/2 ↔ x = 1/2
  constructor <;> intro H <;> linarith only [H]

theorem erdos170.lower_of_rigidity (p : Focus.Lite.Closed Focus.Lite.initPage) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) := by
  intro μ fin hf
  by_contra! h
  obtain ⟨ν,i,g,_,_,m,atom⟩ := Localization.Drift.complete_mass hf h
  have H : 0 < ν.real {1/2} := ENNReal.toReal_pos atom.ne' (measure_ne_top ν _)
  obtain ⟨a,b,f,w,S,_⟩ := Short.selected
  have Z : (Profile.measure a f).real {1/2} = 0 := by
    rw [Cylinder.atomic S.1.atom_pos,ite_eq_right (by norm_num : (1/2:ℝ) ≠ 0)]
  rcases (erdos170.equality_from_cover p S g).mp m with eq|eq
  · rw [eq,Z] at H
    exact (lt_irrefl _ H)
  rw [eq,erdos170.midpoint,Z] at H
  exact (lt_irrefl _ H)

end Erdos170

#check @Erdos170.erdos170.lower_of_rigidity
#print axioms Erdos170.erdos170.distinct_profiles
#print axioms Erdos170.erdos170.mirror_counterexample
#print axioms Erdos170.erdos170.no_increase
#print axioms Erdos170.erdos170.lower_of_rigidity
