module

public import Ruler170.GramOctetInput
public import Ruler170.GramLowBand0

/-! El primer octeto incluye las ocho primeras diagonales y todas las columnas. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

open Ruler170.Wirtinger.Trace.Tau

namespace Low
theorem pilot : Part (input tableLow) (fun _ ↦ g0) 0 1 :=
  checked (by decide +kernel)

end Low

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pilot
#print axioms Low.pilot
