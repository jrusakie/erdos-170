module

public import Ruler170.GapGroup
public import Ruler170.GapDataCenterNRows

/-! Residuo CenterN de las diferencias del hueco. Generado con gap_certificate.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Affine.Spill.Gap.Curve.CenterN

theorem checked : (cropRow (residue .center groupN Curve.middle.n []) shortEnd).test data = true := by
  decide +kernel

theorem certified : BoundsOn (nRow .center Curve.middle) shortEnd := by
  apply regroup groupN_eq
  exact bounds_of_scan (by rw [short_eq]; norm_num) checked propagated
    (by decide +kernel) (by decide +kernel)

end Ruler170.Affine.Spill.Gap.Curve.CenterN
#check @Ruler170.Affine.Spill.Gap.Curve.CenterN.certified
#print axioms Ruler170.Affine.Spill.Gap.Curve.CenterN.certified
