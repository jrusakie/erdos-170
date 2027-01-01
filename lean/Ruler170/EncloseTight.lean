module

public import Ruler170.EncloseDifferential

/-!
# Integer reductions for the first two derivatives
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem curve_left : atLeft coeff = 0 := by decide +kernel
theorem curve_right : coeff.sum = 159591266004424 := by decide +kernel
theorem finish : (up coeff).sum = 0 := by decide +kernel
theorem start : run (up coeff) (M*width) ⟨0,3070000⟩ 0 ⟨-unit,-unit⟩ = true := by
  decide +kernel
theorem early : run (up coeff) (M*width) ⟨0,4000000⟩ 1 ⟨-unit,-528000000000⟩ = true := by
  decide +kernel
theorem turn :
    run coeff M ⟨534400,1596000⟩ 0 ⟨-528560000000,-528558000000⟩ = true := by
  decide +kernel
theorem curvature :
    run (up (up coeff)) (M*width*width) ⟨-9200000,5500000⟩ 8 ⟨-unit,unit⟩ = true := by
  decide +kernel
theorem late :
    run (up (up coeff)) (M*width*width) ⟨-9200000,0⟩ 5 ⟨-530000000000,unit⟩ = true := by
  decide +kernel

end Ruler170.Enclose
#print axioms Ruler170.Enclose.late
