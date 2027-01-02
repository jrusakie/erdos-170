module

public import Ruler170.ReserveBox
public import Ruler170.ReserveBarrierRows

/-! Caída cuadrática del término fijo antes del nudo y positividad de la deuda en el origen. -/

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



open Jets Gap Gap.Curve

namespace Barrier

theorem stop_eq : edge stopAt = 0.1602 := by norm_num [edge,stopAt,B]

theorem bound_real {x : ℝ} (h : x ∈ Icc (0:ℝ) 0.1602) :
    |valAt row x| ≤ (10:ℝ)^219 + 1e63 := by
  have P := box_of_scan (m := height) (U := row) (n := stopAt)
    (by rw [stop_eq]; norm_num) arithmetic propagated small last x (by rwa [stop_eq])
  simpa only [show (height:ℝ) = 10^219 by norm_num [height]] using P

theorem head_eq (x : ℝ) :
    valAt (timesInt (10^40) ((Track.start vNeg).times (Track.start hPos))) x =
      10^220 * headPlus 0 x := by
  have F := leadD_eq 0 x
  norm_num [leadD,combo,val_plus,val_times,Curve.coeff,mag,Jets.S] at F
  rw [val_times]
  norm_num
  exact F

theorem row_eq {x : ℝ} (h : 0 ≤ x) :
    valAt row x = 10^220 * (headPlus 0 x - (0.9 - 3.951*x^2)) := by
  change valAt ((timesInt (10^40) ((Track.start vNeg).times (Track.start hPos))).plus
    (timesInt (-(10^217)) (slide [900,0,-7902]))) x = _
  rw [val_plus,head_eq,val_times,slide_eq _ h]
  norm_num [Jets.E,Jets.val,Nat.factorial]
  ring

theorem fall {x : ℝ} (h : x ∈ Icc (0.00019:ℝ) 0.1602) :
    fixedD 0 x ≤ 1 - 3.95*x^2 := by
  have hx : 0 ≤ x := by linarith only [h.1]
  have F := forward_table (β := 0) (t := x) (by norm_num) ⟨hx,by linarith only [h.2]⟩
  have P := (abs_le.mp (bound_real ⟨hx,h.2⟩)).2
  rw [row_eq hx] at P
  have G : (0.00019:ℝ)^2 ≤ x^2 := by gcongr; exact h.1
  linarith only [P,(abs_le.mp F).2,G]

end Barrier

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem before_bound {x : ℝ} (h : x ∈ Ico (u.b-0.16) u.b) :
    (Borel.slice u.H u.W).val x ≤ 1 - 3.95*x^2 := by
  rw [← D0 d]
  exact Barrier.fall ⟨by linarith only [(begin_bound d).1,h.1],
    h.2.le.trans (begin_bound d).2⟩

theorem floor_ready : Floor u := by
  intro x hx
  exact (before_bound d hx).trans (sub_le_self _ (by positivity))

theorem zero_value (e : Extended u) (k : Tilt) :
    (move u 0).available k = free u k := at_zero d e (floor_ready d) k

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.Barrier.fall
#check @Reserve.before_bound
#check @Reserve.floor_ready
#check @Reserve.zero_value
#print axioms Reserve.Barrier.fall
#print axioms Reserve.before_bound
#print axioms Reserve.floor_ready
#print axioms Reserve.zero_value
