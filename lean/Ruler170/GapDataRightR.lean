module

public import Ruler170.GapNumericEq
public import Ruler170.GapDataRightRRows

/-! Residuo RightR de las diferencias del hueco. Generado con gap_certificate.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Affine.Spill.Gap.Curve.RightR

theorem checked : (cropRow (residue .right groupR Curve.high.r Curve.high.h) longEnd).test data = true := by
  rw [numericalR]
  exact arithmetic

theorem certified : BoundsOn (rRow .right Curve.high) longEnd := by
  apply regroup groupR_eq
  exact bounds_of_scan (by rw [long_eq]) checked propagated
    (by decide +kernel) (by decide +kernel)

end Ruler170.Affine.Spill.Gap.Curve.RightR
#check @Ruler170.Affine.Spill.Gap.Curve.RightR.certified
#print axioms Ruler170.Affine.Spill.Gap.Curve.RightR.certified
