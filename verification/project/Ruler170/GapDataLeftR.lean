module

public import Ruler170.GapNumericEq
public import Ruler170.GapDataLeftRRows

/-! Residuo LeftR de las diferencias del hueco. Generado con gap_certificate.py. -/

@[expose] public section
open Ruler170.Jets
noncomputable section
namespace Ruler170.Affine.Spill.Gap.Curve.LeftR

theorem checked : (cropRow (residue .left groupR Curve.low.r Curve.low.h) longEnd).test data = true := by
  rw [numericalR]
  exact arithmetic

theorem certified : BoundsOn (rRow .left Curve.low) longEnd := by
  apply regroup groupR_eq
  exact bounds_of_scan (by rw [long_eq]) checked propagated
    (by decide +kernel) (by decide +kernel)

end Ruler170.Affine.Spill.Gap.Curve.LeftR
#check @Ruler170.Affine.Spill.Gap.Curve.LeftR.certified
#print axioms Ruler170.Affine.Spill.Gap.Curve.LeftR.certified
