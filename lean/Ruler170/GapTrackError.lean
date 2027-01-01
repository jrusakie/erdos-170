module

public import Ruler170.GapTrackTail

/-! Combinar los controles con factor dos y restar la aproximación sin perder cifras. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

namespace Curve

open Exact.Short Jets

def Node.merge (i : Node) (u : ℤ → Track) :=
  match i with
  | .left => timesInt 2 (u (-46790))
  | .center => ((timesInt 4 (u 7665)).plus (timesInt (-1) (u (-46790)))).plus
      (timesInt (-1) (u 62120))
  | .right => timesInt 2 (u 62120)

def Encodes (u : ℤ → Track) (f : ℝ → ℝ → ℝ) :=
  ∀ (n : ℤ) (t : ℝ), 0 ≤ t → valAt (u n) t = (mag:ℝ)*f (coeff n) t

theorem merge_eq (i : Node) {u : ℤ → Track} {f : ℝ → ℝ → ℝ} (e : Encodes u f)
    {t : ℝ} (h : 0 ≤ t) :
    valAt (i.merge u) t = 2*(mag:ℝ)*i.atRow f t := by
  have a : coeff (-46790) = -0.004679 := by norm_num [coeff]
  have b : coeff 7665 = (-0.004679+0.006212)/2 := by norm_num [coeff]
  have c : coeff 62120 = 0.006212 := by norm_num [coeff]
  cases i <;> simp only [Node.merge,Node.atRow,mid,val_plus,val_times,
    e _ _ h,a,b,c, Int.cast_neg,Int.cast_ofNat,Int.cast_one] <;> ring

def proposal (p q : List ℤ) := Track.start [(B,p),(B+knot,q)]

theorem proposal_eq (p q : List ℤ) {t : ℝ} (h : 0 ≤ t) :
    valAt (proposal p q) t = 10^30 * (pol p t + extra q t) := by
  change Jets.read [(B,p),(B+knot,q)] (1+t) = _
  rw [read_cons,read_cons,read_nil,add_zero,atom,atom]
  simp only [point_add,edge_end,knot_eq,ite_eq_left (le_add_of_nonneg_right h),
    add_le_add_iff_left,add_sub_cancel_left,add_sub_add_left_eq_sub,extra,splice,pol]
  split <;> ring

def residue (i : Node) (u : ℤ → Track) (p q : List ℤ) : Track :=
  (i.merge u).plus (timesInt (-(2*10^190)) (proposal p q))

theorem residue_eq (i : Node) {u : ℤ → Track} {f : ℝ → ℝ → ℝ} (e : Encodes u f)
    (p q : List ℤ) {t : ℝ} (h : 0 ≤ t) :
    valAt (residue i u p q) t =
      2*10^220*(i.atRow f t - (pol p t + extra q t)) := by
  rw [residue,val_plus,val_times,merge_eq i e h,proposal_eq p q h]
  norm_num [mag,Jets.S]
  ring

def displacement : ℕ := 160103*10^39

def cropRow (U : Track) (n : ℕ) := (U.cut (B+n)).right displacement

theorem cropRow_eq (U : Track) (n : ℕ) {t : ℝ} (h : t ≤ edge n) :
    Jets.read (cropRow U n).seq (edge xstart+t) = valAt U t := by
  change Jets.read (Jets.shift displacement (crop (B+n) U.seq)) (edge xstart+t) = _
  have E : edge xstart = 1+edge displacement := (point_add B _).trans (by rw [edge_end]; rfl)
  rw [read_shift,E,show 1+edge displacement+t-edge displacement = 1+t by ring,
    read_crop (by rw [point_add,edge_end]; exact add_le_add_right h _)]
  rfl

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.merge_eq
#check @Gap.Curve.residue_eq
#check @Gap.Curve.cropRow_eq
#print axioms Gap.Curve.merge_eq
#print axioms Gap.Curve.residue_eq
#print axioms Gap.Curve.cropRow_eq
