module

public import Ruler170.SmoothBands

/-! Oscilaciones firmadas en los dos perfiles del extremo inferior de β. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Ruler170.Jets
open Spline

theorem partLowO1 : run rowO Law.LowO.point0 Law.LowO.data1 Law.LowO.point1 = true := by
  decide +kernel

theorem partLowO2 : run rowO Law.LowO.point1 Law.LowO.data2 Law.LowO.point2 = true := by
  decide +kernel

theorem partLowO3 : run rowO Law.LowO.point2 Law.LowO.data3 Law.LowO.point3 = true := by
  decide +kernel

theorem partLowO4 : run rowO Law.LowO.point3 Law.LowO.data4 Law.LowO.point4 = true := by
  decide +kernel

theorem boundLowO : Spline.Bounded Law.LowO.table rowO := by
  have t : run rowO Law.LowO.init Law.LowO.pulses Law.LowO.point4 = true := by
    simp only [Law.LowO.pulses,List.append_assoc]
    exact (Spline.append start_low (Spline.append partLowO1 (Spline.append partLowO2 (Spline.append partLowO3 partLowO4))))
  refine verify_bend (d := Law.LowO.point4) t (by decide +kernel) (by decide +kernel) ?_
  simp [rowO,band]

theorem partLowI0 : run rowI Law.LowI.init Law.LowI.data0 Law.LowI.point0 = true := by
  decide +kernel

theorem partLowI1 : run rowI Law.LowI.point0 Law.LowI.data1 Law.LowI.point1 = true := by
  decide +kernel

theorem partLowI2 : run rowI Law.LowI.point1 Law.LowI.data2 Law.LowI.point2 = true := by
  decide +kernel

theorem partLowI3 : run rowI Law.LowI.point2 Law.LowI.data3 Law.LowI.point3 = true := by
  decide +kernel

theorem boundLowI : Spline.Bounded Law.LowI.table rowI := by
  have t : run rowI Law.LowI.init Law.LowI.pulses Law.LowI.point3 = true := by
    simp only [Law.LowI.pulses,List.append_assoc]
    exact (Spline.append partLowI0 (Spline.append partLowI1 (Spline.append partLowI2 partLowI3)))
  refine verify_bend (d := Law.LowI.point3) t (by decide +kernel) (by decide +kernel) ?_
  simp [rowI,band]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.boundLowO
#check @Smooth.boundLowI
#print axioms Smooth.boundLowO
#print axioms Smooth.boundLowI
