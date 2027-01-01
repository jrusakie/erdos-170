module

public import Ruler170.ShiftLowFrontB

/-! Verificación de la identidad exacta y de las cotas. Propuestas de shift_data.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Jets.Ranges.Spline.Low.Front

def inputT := errorT low Ruler170.Exact.Short.B table jump
def pulses := PartA.pulses ++ PartB.pulses

theorem propagated : Ranges.scan PartA.band Caps.origin pulses PartB.finish = true :=
  Ranges.concat PartA.propagated PartB.propagated

theorem checked : (inputT.cut (tick 185)).test pulses = true := by
  decide +kernel

theorem certified : Verified inputT PartA.band := by
  exact verify checked propagated (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Ruler170.Jets.Ranges.Spline.Low.Front
#check @Ruler170.Jets.Ranges.Spline.Low.Front.certified
#print axioms Ruler170.Jets.Ranges.Spline.Low.Front.certified
