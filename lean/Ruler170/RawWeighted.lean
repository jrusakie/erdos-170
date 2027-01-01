module

public import Ruler170.RawCheck

/-! Transferencia del error de producto por la raíz positiva del peso. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Jets

def rightU (n : ℤ) := Polygon.diff (Track.start
  [(0,[GapNumeric.tipZ n * 10^180]),(knot,[-Law.firstP n * 10^180])]) (Law.frontI n)

theorem rightU_eq (n : ℤ) {x : ℝ} (p : 0 ≤ x) :
    Law.actual (rightU n) x =
      Gap.tip (Gap.Curve.coeff n) - (if b₀ ≤ x then Gap.Curve.coeff n * Law.slope0 else 0)
      - Law.actual (Law.frontI n) x := by
  simp only [Law.actual,rightU,Polygon.difference,Law.start_read,read_cons,read_nil,atom,knot_eq,
    show edge 0 = 0 by simp [edge],ite_eq_left p,Gap.Curve.coeff,Law.slope0,GapNumeric.tipZ,
    Law.firstP,Gap.tip,Gap.inverse,Gap.inverseSq,E_eq,horner]
  split <;> push_cast <;> ring

variable {b x f g y : ℝ}

theorem RootFit.first (r : RootFit b x) (h : |f| ≤ 3)
    (e : |y - expPoly risePoly x * f| ≤ 0.0000291) :
    |(√(Borel.weight b x))⁻¹*y - f| ≤ 0.00017 := by
  have P := mul_le_mul r.rise h (abs_nonneg _) (by norm_num)
  rw [← abs_mul,sub_mul] at P
  have L : 0 < √(Borel.weight b x) := lt_of_lt_of_le (by norm_num) r.lower
  rw [← mul_le_mul_iff_right₀ L,← abs_of_pos L,← abs_mul,abs_of_pos L,mul_sub,
    mul_inv_cancel_left₀ L.ne',abs_le]
  constructor <;> linarith only [abs_le.mp P,abs_le.mp e,r.lower]

theorem RootFit.second (r : RootFit b x) (h : |g| ≤ 2)
    (e : |y - expPoly fallPoly x * g| ≤ 0.0000751 + 0.06 * strip b x) :
    |√(Borel.weight b x)*y - g| ≤ 0.00017 + strip b x := by
  have P := mul_le_mul r.fall h (abs_nonneg _) (by norm_num)
  rw [← abs_mul,sub_mul] at P
  have L : 0 < √(Borel.weight b x) := lt_of_lt_of_le (by norm_num) r.lower
  have E : |y - (√(Borel.weight b x))⁻¹ * g| ≤ 0.0000761 + 0.06 * strip b x := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp P,abs_le.mp e]
  have C := mul_le_mul r.upper E (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos L,← abs_mul,abs_of_pos L,mul_sub,mul_inv_cancel_left₀ L.ne'] at C
  exact C.trans (by linarith only [strip_nn b x])

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.rightU_eq
#check @RawPrice.RootFit.first
#check @RawPrice.RootFit.second
#print axioms RawPrice.rightU_eq
#print axioms RawPrice.RootFit.first
#print axioms RawPrice.RootFit.second
