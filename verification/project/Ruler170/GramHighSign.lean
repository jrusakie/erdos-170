module

public import Ruler170.GramHighPass177

/-! Prueba del signo superior del plan con los ejes escogidos. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

open Ruler170.Wirtinger.Trace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Wirtinger.Trace.Tau
namespace High

theorem exact_rows : Part tableHigh.full prefix177 0 177 :=
  by rw [← chart_eq]; exact pass177

theorem upper : UpperTest ((plan chosenTable).sign 0.6219 0.0071) :=
  exact_rows.upper tableHigh_valid

end High

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.exact_rows
#check @High.upper
#print axioms High.exact_rows
#print axioms High.upper
