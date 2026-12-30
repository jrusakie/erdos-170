module

public import Ruler170.FocusMinimum
public import Ruler170.FocusAlternate

/-!
# Rigidity at the minimum and the strict finite inequality

The equality argument uses the unperturbed measure. The two orientations
are distinct since their atoms lie at opposite endpoints.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Stationary Ruler170.Reduction

theorem erdos170.restricted_equality {a b : ℝ} {h w : ℝ → ℝ}
    (S : Solution a b h w) {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : SparseRulers.Feasible μ) :
    μ.real (Icc 0 1) = Short.answer ↔
      μ = Profile.measure a h ∨ μ = reflect (Profile.measure a h) :=
  erdos170.equality_from_cover Focus.Lite.Path.Cover.complete S hf

theorem erdos170.lower_by_rigidity :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.lower_of_rigidity Focus.Lite.Path.Cover.complete

/-- This set equality includes feasibility in both directions. -/
theorem erdos170.minimizers {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) :
    {μ : Measure ℝ | IsFiniteMeasure μ ∧ SparseRulers.Feasible μ ∧
        μ.real (Icc 0 1) = Short.answer} =
      {Profile.measure a h, reflect (Profile.measure a h)} := by
  have P := S.1.profile
  have H := P.feasible (Profile.window S.1.atom (axis_bounds S.1.start).1)
  have M : (Profile.measure a h).real (Icc 0 1) = Short.answer :=
    P.mass.trans (Short.solution_mass S)
  ext μ
  rw [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨i,f,e⟩
    exact (erdos170.restricted_equality S f).mp e
  have : IsFiniteMeasure (Profile.measure a h) := P.finite
  rintro (rfl|rfl)
  · exact ⟨P.finite,H,M⟩
  exact ⟨inferInstance,reflect_feasible H,(mass_reflect _).trans M⟩

theorem erdos170.strict_finite (n : ℕ) :
    Short.answer * √((n:ℝ)+1) + 1/exp 1 < (F n:ℝ)+1 :=
  Cylinder.strict Focus.Lite.Path.Cover.complete n

theorem erdos170.finite_floor (n : ℕ) :
    ⌊Short.answer * √((n:ℝ)+1) + 1/exp 1⌋₊ ≤ F n :=
  Cylinder.floor_le Focus.Lite.Path.Cover.complete n

end Erdos170

#check @Erdos170.erdos170.restricted_equality
#check @Erdos170.erdos170.lower_by_rigidity
#check @Erdos170.erdos170.distinct_profiles
#check @Erdos170.erdos170.minimizers
#check @Erdos170.erdos170.strict_finite
#check @Erdos170.erdos170.finite_floor
#print axioms Erdos170.erdos170.restricted_equality
#print axioms Erdos170.erdos170.lower_by_rigidity
#print axioms Erdos170.erdos170.distinct_profiles
#print axioms Erdos170.erdos170.minimizers
#print axioms Erdos170.erdos170.strict_finite
#print axioms Erdos170.erdos170.finite_floor
