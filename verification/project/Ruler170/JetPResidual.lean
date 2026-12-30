module

public import Ruler170.JetPChain

/-!
# Pointwise residuals for the tangent profile

The equality and the interval tests use the same train, including all
control cuts and the final point.
-/

@[expose] public section
open Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem tangentRows_test : tangentCode.test tangentRows = true := by
  rw [tangentCode,pNeg_eq,pPos_eq,pEnd_eq]
  exact tangentRows_ok

theorem tangent_residuals :
    (∀ t ∈ Icc b₀ 1, |linear a₀ seed.val slope.val t + seed.val t| ≤ 2.63e-43) ∧
    ∀ t ∈ Ico 0.160103 b₀, |a₀*slope.val b₀ +
      corr seed.val slope.val t + corr slope.val seed.val t| ≤ 0.00084 :=
  tangent_bridge tangentRows_test tangentRows_bounds

theorem p_tangent (t : ℝ) (h : t ∈ Icc b₀ 1) :
    |linear a₀ seed.val slope.val t + seed.val t| ≤ 2.63e-43 :=
  tangent_residuals.1 t h

theorem p_left (t : ℝ) (h : t ∈ Ico 0.160103 b₀) :
    |a₀*slope.val b₀ + corr seed.val slope.val t + corr slope.val seed.val t| ≤ 0.00084 :=
  tangent_residuals.2 t h

end Ruler170.Jets
#print axioms Ruler170.Jets.tangentRows_test
#print axioms Ruler170.Jets.p_tangent
#print axioms Ruler170.Jets.p_left
