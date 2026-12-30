module

public import Ruler170.GapNumericEq
public import Ruler170.GapDataLeftNRows

/-! Residuo LeftN de las diferencias del hueco. Generado con gap_certificate.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Affine.Spill.Gap.Curve.LeftN

theorem checked : (cropRow (residue .left groupN Curve.low.n []) shortEnd).test data = true := by
  rw [numericalN]
  exact arithmetic

theorem certified : BoundsOn (nRow .left Curve.low) shortEnd := by
  apply regroup groupN_eq
  exact bounds_of_scan (by rw [short_eq]; norm_num) checked propagated
    (by decide +kernel) (by decide +kernel)

end Ruler170.Affine.Spill.Gap.Curve.LeftN
#check @Ruler170.Affine.Spill.Gap.Curve.LeftN.certified
#print axioms Ruler170.Affine.Spill.Gap.Curve.LeftN.certified
