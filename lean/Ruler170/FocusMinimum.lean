module

public import Ruler170.FocusCanopy
public import Ruler170.FocusCover
public import Ruler170.FocusSelection
public import Ruler170.TinyResult

/-!
# The minimum over all finite feasible measures

The arithmetic cover starts at the initial page. Its semantic interpretation
applies to a marked counterexample constructed from an arbitrary strict
improvement. No decomposition of the competing measure is an input.
The upper bound uses the profile itself. The all-span transfer then identifies
the original sequence, independently of rigidity or the optional fast reader.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Stationary
open SparseRulers.Reference (feasibleMasses rulerConstant rulerConstant_eq_inf tendsto_ruler_minimum)

theorem erdos170.restricted_lower :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.marked_lower (Focus.Lite.to_five Focus.Lite.Path.Cover.complete)

/-- The witness is produced by the integral equations before using any lower bound. -/
theorem erdos170.restricted_profile :
    ∃ a b h w, Solution a b h w ∧ Short.answer = mass a h ∧
      IsFiniteMeasure (Profile.measure a h) ∧ SparseRulers.Feasible (Profile.measure a h) ∧
      (Profile.measure a h).real (Icc 0 1) = Short.answer := by
  obtain ⟨a,b,h,w,S,E⟩ := Short.selected
  have P := S.1.profile
  have W := Profile.window S.1.atom (axis_bounds S.1.start).1
  exact ⟨a,b,h,w,S,E,P.finite,P.feasible W,P.mass.trans E.symm⟩

theorem erdos170.restricted_minimum : IsLeast feasibleMasses Short.answer := by
  obtain ⟨a,_,h,_,_,_,fin,hf,hm⟩ := erdos170.restricted_profile
  refine ⟨⟨Profile.measure a h,fin,hf,hm⟩,?_⟩
  rintro _ ⟨μ,i,g,rfl⟩
  exact erdos170.restricted_lower μ i g

theorem erdos170.restricted_constant : rulerConstant = Short.answer :=
  rulerConstant_eq_inf.trans erdos170.restricted_minimum.csInf_eq

/-- All lengths in the original problem, with the answer given by a rational series. -/
theorem erdos170.restricted_limit :
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) := by
  apply (target_eq _).mpr
  rw [← erdos170.restricted_constant]
  exact tendsto_ruler_minimum

/-- An equivalent description entirely in terms of the three integral equations. -/
theorem erdos170.restricted_iff (c : ℝ) :
    Tendsto (fun N => F N / √N) atTop (𝓝 c) ↔ Value c := by
  rw [Short.value_iff]
  exact ⟨fun h ↦ tendsto_nhds_unique h erdos170.restricted_limit,
    fun h ↦ h.symm ▸ erdos170.restricted_limit⟩

theorem erdos170.restricted_value : erdos170.answer = Short.answer :=
  tendsto_nhds_unique erdos170 erdos170.restricted_limit

end Erdos170

#check @Erdos170.erdos170.restricted_lower
#check @Erdos170.erdos170.restricted_profile
#check @Erdos170.erdos170.restricted_minimum
#check @Erdos170.erdos170.restricted_constant
#check @Erdos170.erdos170.restricted_limit
#check @Erdos170.erdos170.restricted_iff
#check @Erdos170.erdos170.restricted_value
#print axioms Erdos170.erdos170.restricted_lower
#print axioms Erdos170.erdos170.restricted_profile
#print axioms Erdos170.erdos170.restricted_minimum
#print axioms Erdos170.erdos170.restricted_limit
#print axioms Erdos170.erdos170.restricted_iff
#print axioms Erdos170.erdos170.restricted_value
