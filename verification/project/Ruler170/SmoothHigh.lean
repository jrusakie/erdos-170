module

public import Ruler170.SmoothBands

/-! Oscilaciones firmadas en los dos perfiles del extremo superior de β. -/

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

theorem partHighO0 : run rowO Law.HighO.init Law.HighO.data0 Law.HighO.point0 = true := by
  decide +kernel

theorem partHighO1 : run rowO Law.HighO.point0 Law.HighO.data1 Law.HighO.point1 = true := by
  decide +kernel

theorem partHighO2 : run rowO Law.HighO.point1 Law.HighO.data2 Law.HighO.point2 = true := by
  decide +kernel

theorem partHighO3 : run rowO Law.HighO.point2 Law.HighO.data3 Law.HighO.point3 = true := by
  decide +kernel

theorem partHighO4 : run rowO Law.HighO.point3 Law.HighO.data4 Law.HighO.point4 = true := by
  decide +kernel

theorem boundHighO : Spline.Bounded Law.HighO.table rowO := by
  have t : run rowO Law.HighO.init Law.HighO.pulses Law.HighO.point4 = true := by
    simp only [Law.HighO.pulses,List.append_assoc]
    exact (Spline.append partHighO0 (Spline.append partHighO1 (Spline.append partHighO2 (Spline.append partHighO3 partHighO4))))
  refine verify_bend (d := Law.HighO.point4) t (by decide +kernel) (by decide +kernel) ?_
  simp [rowO,band]

theorem partHighI0 : run rowI Law.HighI.init Law.HighI.data0 Law.HighI.point0 = true := by
  decide +kernel

theorem partHighI1 : run rowI Law.HighI.point0 Law.HighI.data1 Law.HighI.point1 = true := by
  decide +kernel

theorem partHighI2 : run rowI Law.HighI.point1 Law.HighI.data2 Law.HighI.point2 = true := by
  decide +kernel

theorem partHighI3 : run rowI Law.HighI.point2 Law.HighI.data3 Law.HighI.point3 = true := by
  decide +kernel

theorem boundHighI : Spline.Bounded Law.HighI.table rowI := by
  have t : run rowI Law.HighI.init Law.HighI.pulses Law.HighI.point3 = true := by
    simp only [Law.HighI.pulses,List.append_assoc]
    exact (Spline.append partHighI0 (Spline.append partHighI1 (Spline.append partHighI2 partHighI3)))
  refine verify_bend (d := Law.HighI.point3) t (by decide +kernel) (by decide +kernel) ?_
  simp [rowI,band]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.boundHighO
#check @Smooth.boundHighI
#print axioms Smooth.boundHighO
#print axioms Smooth.boundHighI
