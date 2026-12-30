module

public import Ruler170.GapNumericEq
public import Ruler170.GapDataCenterRRows

/-! Residuo CenterR de las diferencias del hueco. Generado con gap_certificate.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Affine.Spill.Gap.Curve.CenterR

theorem checked : (cropRow (residue .center groupR Curve.middle.r Curve.middle.h) longEnd).test data = true := by
  rw [numericalR]
  exact arithmetic

theorem certified : BoundsOn (rRow .center Curve.middle) longEnd := by
  apply regroup groupR_eq
  exact bounds_of_scan (by rw [long_eq]) checked propagated
    (by decide +kernel) (by decide +kernel)

end Ruler170.Affine.Spill.Gap.Curve.CenterR
#check @Ruler170.Affine.Spill.Gap.Curve.CenterR.certified
#print axioms Ruler170.Affine.Spill.Gap.Curve.CenterR.certified
