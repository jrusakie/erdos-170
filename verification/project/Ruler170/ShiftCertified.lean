module

public import Ruler170.ShiftLowFront
public import Ruler170.ShiftLowBack
public import Ruler170.ShiftHighFront
public import Ruler170.ShiftHighBack

/-! Enlace de los cuatro certificados con los dos promedios del frente exacto. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Ruler170.Jets.Ranges

theorem checked_low : Checks Spline.low Spline.last Spline.Low.table Spline.Low.jump :=
  ⟨Spline.Low.Front.certified,Spline.Low.Back.certified⟩

theorem checked_high : Checks Spline.high (.start []) Spline.High.table 0 :=
  ⟨Spline.High.Front.certified,Spline.High.Back.certified⟩

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem accurate_low :
    Spline.Accurate (right u.H u.W).val Spline.Low.table Spline.Low.jump :=
  fit_low d checked_low

theorem accurate_high :
    Spline.Accurate u.phi.val Spline.High.table 0 :=
  fit_high d checked_high

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.checked_low
#check @Shift.checked_high
#check @Shift.accurate_low
#check @Shift.accurate_high
#print axioms Shift.checked_low
#print axioms Shift.checked_high
#print axioms Shift.accurate_low
#print axioms Shift.accurate_high
