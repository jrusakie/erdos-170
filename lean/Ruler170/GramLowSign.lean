module

public import Ruler170.GramLowPass177

/-! Prueba del signo inferior del plan con los ejes escogidos. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

open Ruler170.Wirtinger.Trace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Wirtinger.Trace.Tau
namespace Low

theorem exact_rows : Part tableLow.full prefix177 0 177 :=
  by rw [← chart_eq]; exact pass177

theorem upper : UpperTest ((plan chosenTable).sign 0.6219 (-0.0048)) :=
  exact_rows.upper tableLow_valid

end Low

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.exact_rows
#check @Low.upper
#print axioms Low.exact_rows
#print axioms Low.upper
