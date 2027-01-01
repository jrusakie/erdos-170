module

public import Ruler170.FocusContact
public import Ruler170.FocusMinimum

/-! The minimum in the intrinsic equation only uses the direct comparison. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Ruler170.Contact
open Exact Stationary Erdos170

theorem lower {g : ℝ → ℝ} (G : Shape g) : Short.answer ≤ cost g :=
  (erdos170.restricted_lower _ G.trial.finite G.feasible).trans_eq G.mass_eq

theorem minimum : IsLeast costs Short.answer := by
  obtain ⟨a,b,h,w,S,_⟩ := Short.selected
  refine ⟨⟨h,attained S⟩,?_⟩
  rintro _ ⟨g,G,rfl⟩
  exact lower G

theorem characterization (x : ℝ) :
    Tendsto (fun n => Erdos170.F n / √n) atTop (𝓝 x) ↔ IsLeast costs x := by
  constructor
  · intro e
    rw [tendsto_nhds_unique e erdos170.restricted_limit]
    exact minimum
  intro e
  rw [e.unique minimum]
  exact erdos170.restricted_limit

end Ruler170.Contact
#check @Ruler170.Contact.characterization
#print axioms Ruler170.Contact.lower
#print axioms Ruler170.Contact.minimum
#print axioms Ruler170.Contact.characterization
