module

public import Ruler170.JointChecks

/-! Las cuatro tablas de los dos núcleos concretos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem lag_bottom : test (phi (-48)) offsetNum offsetDen 945 945 B 1216 = true := by
  decide +kernel

theorem line_top : test (eta 71) 0 1 16 12 knot 1580 = true := by decide +kernel
theorem line_bottom : test (eta (-48)) 0 1 19 14 knot 1610 = true := by decide +kernel

theorem lag_same : same dual.rows yData.rows = true := by decide +kernel
theorem line_same : same forward.rows slope.rows = true := by decide +kernel

open IntegerAxes

theorem phi_eq (r : ℤ) (x : ℝ) :
    (plan chosenTable).diff (r/10000) x = 1/centre/0.11 + (phi r).val |x| := by
  rw [show (plan chosenTable).diff (r/10000) x =
    (referencePlan chosen chosenTable).diff (r/10000) |x| by
      rw [plan,Plan.diff,Plan.diff,abs_abs] ]
  rw [reference_diff _ _ _ (abs_nonneg x),phi,joined_val dual_ok y_ok lag_same]
  change (1/centre - dual.val |x| + (r/10000:ℝ) * yData.val |x|)/0.11 = _
  push_cast
  ring

theorem line_eq (r : ℤ) (x : ℝ) :
    (plan chosenTable).line (r/10000) x = (eta r).val x := by
  rw [plan,reference_line,eta,joined_val forward_ok slope_ok line_same]
  push_cast
  ring

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @lag_bottom
#check @line_top
#check @line_bottom
#check @phi_eq
#check @line_eq
#print axioms lag_bottom
#print axioms line_top
#print axioms line_bottom
#print axioms phi_eq
#print axioms line_eq
