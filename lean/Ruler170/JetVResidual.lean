module

public import Ruler170.JetVChain

/-!
# The two pointwise residuals of the adjoint profile

The equality test and all the interval bounds refer to the same list.
-/

@[expose] public section
open Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem adjointRows_test : adjointCode.test adjointRows = true := by
  rw [adjointCode,vNeg_eq,vPos_eq,vEnd_eq]
  exact adjointRows_ok

theorem adjoint_residuals :
    (∀ t ∈ Icc b₀ 1, |adj a₀ seed.val dual.val t - 1| ≤ 1e-32) ∧
    ∀ t ∈ Ico 0.160103 b₀, |a₀*dual.val b₀ + symm dual.val seed.val t - 1| ≤ 0.00012 :=
  adjoint_bridge adjointRows_test adjointRows_bounds

theorem v_transpose (t : ℝ) (h : t ∈ Icc b₀ 1) :
    |adj a₀ seed.val dual.val t - 1| ≤ 1e-32 :=
  adjoint_residuals.1 t h

theorem v_left (t : ℝ) (h : t ∈ Ico 0.160103 b₀) :
    |a₀*dual.val b₀ + symm dual.val seed.val t - 1| ≤ 0.00012 :=
  adjoint_residuals.2 t h

end Ruler170.Jets
#print axioms Ruler170.Jets.adjointRows_test
#print axioms Ruler170.Jets.v_transpose
#print axioms Ruler170.Jets.v_left
