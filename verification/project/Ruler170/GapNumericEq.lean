module

public import Ruler170.GapGroup
public import Ruler170.GapNumeric

/-! Identidad de los cálculos de memoria reducida y los trenes que representan las funciones. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

namespace Curve

open Exact.Short Jets

def Node.light (i : Node) (u : ℤ → Track) :=
  match i with
  | .left => GapNumeric.left u
  | .center => GapNumeric.center u
  | .right => GapNumeric.right u

theorem numericalD (i : Node) (p q : List ℤ) :
    cropRow (residue i groupD p q) shortEnd =
      GapNumeric.onRow (i.light GapNumeric.groupD) p q GapNumeric.shortEnd := by
  cases i <;> rfl

theorem numericalN (i : Node) (p q : List ℤ) :
    cropRow (residue i groupN p q) shortEnd =
      GapNumeric.onRow (i.light GapNumeric.groupN) p q GapNumeric.shortEnd := by
  cases i <;> rfl

theorem numericalR (i : Node) (p q : List ℤ) :
    cropRow (residue i groupR p q) longEnd =
      GapNumeric.onRow (i.light GapNumeric.groupR) p q GapNumeric.longEnd := by
  cases i <;> rfl

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.numericalD
#check @Gap.Curve.numericalR
#check @Gap.Curve.numericalN
#print axioms Gap.Curve.numericalD
#print axioms Gap.Curve.numericalR
#print axioms Gap.Curve.numericalN
