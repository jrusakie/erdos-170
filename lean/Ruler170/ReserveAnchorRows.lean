module

public import Ruler170.ReserveAnchor

/-! Lectura de los coeficientes sin aproximar de nuevo las tres filas certificadas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Gap
variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem anchor_rows : 2.30174 ≤ anchor u ∧ |read u.Y u.P| ≤ 9.103 := by
  have t : (0:ℝ) ∈ Icc (0:ℝ) 0.16 := ⟨le_rfl,by norm_num⟩
  have a := abs_le.mp (Gap.samples.left.plus t)
  have b := abs_le.mp (Gap.samples.center.plus t)
  have c := abs_le.mp (Gap.samples.right.plus t)
  simp only [Gap.Curve.Node.atRow,Gap.mid,Gap.Curve.pol,Gap.Curve.low,Gap.Curve.middle,
    Gap.Curve.high,Jets.E_zero,fixed_at d] at a b c
  rw [abs_le]
  constructor
  · linarith only [a,b,c]
  constructor <;> linarith only [a,b,c]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.anchor_rows
#print axioms Reserve.anchor_rows
