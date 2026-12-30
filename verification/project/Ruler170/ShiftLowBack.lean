module

public import Ruler170.ShiftLowBackA

/-! Verificación de la identidad exacta y de las cotas. Propuestas de shift_data.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Jets.Ranges.Spline.Low.Back

def inputT := errorT last 0 table jump
def pulses := PartA.pulses

theorem propagated : Ranges.scan PartA.band Caps.origin pulses PartA.finish = true :=
  PartA.propagated

theorem checked : (inputT.cut (tick 116)).test pulses = true := by
  decide +kernel

theorem certified : Verified inputT PartA.band := by
  exact verify checked propagated (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Ruler170.Jets.Ranges.Spline.Low.Back
#check @Ruler170.Jets.Ranges.Spline.Low.Back.certified
#print axioms Ruler170.Jets.Ranges.Spline.Low.Back.certified
