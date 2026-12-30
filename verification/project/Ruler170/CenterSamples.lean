module

public import Ruler170.CenterIdentity

/-! Lectura de los tres trenes que intervienen en el precio central. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary Ruler170.Jets.Ranges

theorem sample_high (t : ℝ) :
    sample Polygon.high (1+t) =
      -(Gap.approx true forward slope (1+t) + Gap.approx true slope forward (1+t)) := by
  simp only [Gap.approx,Gap.operation,Jets.pNeg_eq,Jets.pPos_eq,Jets.hNeg_eq,Jets.hPos_eq,
    Jets.evalT, show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  change Jets.read (Jets.scale (-1) (Jets.mix Jets.hNeg Jets.pPos ++ Jets.mix Jets.pNeg Jets.hPos))
    (1+t) / (10:ℝ)^180 = _
  rw [Jets.read_scale,Jets.read_add,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div,add_div]

theorem sample_last (t : ℝ) :
    sample Polygon.last t = Gap.approx false dual slope t - Gap.approx false yData forward t := by
  simp only [Gap.approx,Gap.operation,Jets.vPos_eq,Jets.pPos_eq,Jets.yPos_eq,Jets.hPos_eq,
    Jets.evalT, show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  rw [sample,Polygon.last,Polygon.difference,sub_div]
  rfl

theorem sample_low (t : ℝ) :
    sample Polygon.low (1+t) =
      (Gap.approx true dual slope (1+t) - Gap.approx true yData forward (1+t)) +
       sample Polygon.last t := by
  simp only [Gap.approx,Gap.operation,Jets.vNeg_eq,Jets.pPos_eq,Jets.yNeg_eq,Jets.hPos_eq,
    Jets.evalT, show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  change Jets.read ((Polygon.diff (mulT Jets.vNeg Jets.pPos)
    (mulT Jets.yNeg Jets.hPos)).seq ++ Jets.shift B Polygon.last.seq) (1+t) / (10:ℝ)^180 = _
  rw [Jets.read_add,Jets.read_shift,edge_end,add_sub_cancel_left,add_div,Polygon.difference,sub_div]
  rfl

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.sample_high
#check @Wide.sample_last
#check @Wide.sample_low
#print axioms Wide.sample_high
#print axioms Wide.sample_last
#print axioms Wide.sample_low
