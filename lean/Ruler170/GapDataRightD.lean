module

public import Ruler170.GapNumericEq
public import Ruler170.GapDataRightDRows

/-! Residuo RightD de las diferencias del hueco. Generado con gap_certificate.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Affine.Spill.Gap.Curve.RightD

theorem checked : (cropRow (residue .right groupD Curve.high.d []) shortEnd).test data = true := by
  rw [numericalD]
  exact arithmetic

theorem certified : BoundsOn (dRow .right Curve.high) shortEnd := by
  apply regroup groupD_eq
  exact bounds_of_scan (by rw [short_eq]; norm_num) checked propagated
    (by decide +kernel) (by decide +kernel)

end Ruler170.Affine.Spill.Gap.Curve.RightD
#check @Ruler170.Affine.Spill.Gap.Curve.RightD.certified
#print axioms Ruler170.Affine.Spill.Gap.Curve.RightD.certified
