module

public import Ruler170.GapNumericEq
public import Ruler170.GapDataRightNRows

/-! Residuo RightN de las diferencias del hueco. Generado con gap_certificate.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Affine.Spill.Gap.Curve.RightN

theorem checked : (cropRow (residue .right groupN Curve.high.n []) shortEnd).test data = true := by
  rw [numericalN]
  exact arithmetic

theorem certified : BoundsOn (nRow .right Curve.high) shortEnd := by
  apply regroup groupN_eq
  exact bounds_of_scan (by rw [short_eq]; norm_num) checked propagated
    (by decide +kernel) (by decide +kernel)

end Ruler170.Affine.Spill.Gap.Curve.RightN
#check @Ruler170.Affine.Spill.Gap.Curve.RightN.certified
#print axioms Ruler170.Affine.Spill.Gap.Curve.RightN.certified
