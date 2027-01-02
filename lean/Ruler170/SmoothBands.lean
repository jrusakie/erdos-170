module

public import Ruler170.SmoothDifference

/-! Bandas de la curvatura sin integrar de nuevo las tablas. -/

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

def band (l r : ℕ) (u v : ℤ) : Zone := ⟨l,r,⟨u*1000,0⟩,⟨v*1000,0⟩⟩

def rowO := [band 5 22 1 100, band 5 36 80 100, band 5 111 140 100, band 43 107 140 5]
def rowI := [band 5 111 100 60, band 34 111 100 10]

theorem start_low :
    run rowO Law.LowO.init Law.LowO.data0 Law.LowO.point0 = true := by decide +kernel

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.start_low
#print axioms Smooth.start_low
