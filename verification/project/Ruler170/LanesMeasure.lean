module

public import Ruler170.LanesReference

/-!
# Closed checks of the scalar and all 1,199 node values
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

theorem sampleP₁ : interval (testP model) 0 160 = true := by decide +kernel
theorem sampleP₂ : interval (testP model) 160 164 = true := by decide +kernel
theorem sampleP₃ : interval (testP model) 324 475 = true := by decide +kernel
theorem sampleQ₁ : interval (testQ model) 0 130 = true := by decide +kernel
theorem sampleQ₂ : interval (testQ model) 130 130 = true := by decide +kernel
theorem sampleQ₃ : interval (testQ model) 260 140 = true := by decide +kernel

theorem samples : Samples model := by
  refine ⟨scalar,?_,?_⟩
  · intro j hj
    rcases lt_or_ge j 160 with h|h
    · exact interval_ok sampleP₁ j (Nat.zero_le _) h
    rcases lt_or_ge j 324 with u|u
    · exact interval_ok sampleP₂ j h u
    exact interval_ok sampleP₃ j u hj
  intro j hj
  rcases lt_or_ge j 130 with h|h
  · exact interval_ok sampleQ₁ j (Nat.zero_le _) h
  rcases lt_or_ge j 260 with u|u
  · exact interval_ok sampleQ₂ j h u
  exact interval_ok sampleQ₃ j u hj

end Ruler170.Lanes
#print axioms Ruler170.Lanes.samples
