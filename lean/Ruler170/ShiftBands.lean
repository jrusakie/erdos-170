module

public import Ruler170.ShiftSum
public import Ruler170.ShiftCertified

/-! Cobro completo de las dos interpolantes para la fuente exacta. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Grid

theorem check0 : scanBill 5 Spline.Low.bands = true := by decide +kernel

theorem check1 : scanBill 5 Spline.High.bands = true := by decide +kernel

theorem low_num : pay (Spline.Low.bands.map (total false)).sum ≤ 6.85 := by
  have E : (Spline.Low.bands.map (total false)).sum ≤ 4110 * 10^18 := by decide +kernel
  have j : ((Spline.Low.bands.map (total false)).sum : ℝ) ≤ 4110 * 10^18 := by exact_mod_cast E
  exact (div_le_div_of_nonneg_right j (by norm_num : (0:ℝ) ≤ 600*10^18)).trans (by norm_num)

theorem high_num : pay (Spline.High.bands.map (total true)).sum ≤ 182 := by
  have E : (Spline.High.bands.map (total true)).sum ≤ 109200 * 10^18 := by decide +kernel
  have j : ((Spline.High.bands.map (total true)).sum : ℝ) ≤ 109200 * 10^18 := by exact_mod_cast E
  exact (div_le_div_of_nonneg_right j (by norm_num : (0:ℝ) ≤ 600*10^18)).trans (by norm_num)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem low_cost (h : (1e-7:ℝ) ≤ u.V) :
    Wide.weighted u.loL (-4) ≤ u.V^2 * 6.85 + peak 0.26 u.V * u.V := by
  have P := ledger_price d (f := right u.H u.W) (accurate_low d)
    (c := 0.26) (by norm_num [Spline.coef,Spline.Low.jump]) (.inr rfl)
    h Spline.Low.certified (account false check0)
  exact P.trans (add_le_add (mul_le_mul_of_nonneg_left low_num (sq_nonneg _)) le_rfl)

theorem high_cost (h : (1e-7:ℝ) ≤ u.V) :
    Wide.weighted u.hiL 4 ≤ u.V^2 * 182 := by
  have P := ledger_price d (f := u.phi) (accurate_high d)
    (c := 0) (by norm_num [Spline.coef]) (.inl rfl)
    h Spline.High.certified (account true check1)
  have e : Wide.weighted u.hiL 4 = Wide.weighted (mean u.law u.phi-u.phi) 4 := by
    unfold Wide.weighted
    apply intervalIntegral.integral_congr
    intro x _
    change (u.phi.val x-(mean u.law u.phi).val x)^2 * _ =
      ((mean u.law u.phi).val x-u.phi.val x)^2 * _
    ring
  rw [e]
  rw [show peak 0 u.V = 0 by simp [peak],zero_mul,add_zero] at P
  exact P.trans (mul_le_mul_of_nonneg_left high_num (sq_nonneg _))

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.low_num
#check @Shift.high_num
#check @Shift.low_cost
#check @Shift.high_cost
#print axioms Shift.low_num
#print axioms Shift.high_num
#print axioms Shift.low_cost
#print axioms Shift.high_cost
