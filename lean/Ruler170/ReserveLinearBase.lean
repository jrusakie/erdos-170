module

public import Ruler170.ReserveTiltedSlack

/-! Agrupación del término lineal con la pendiente completa de la deuda. -/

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

def shoulder (u : Front) (k : Tilt) := read (slope u k) u.H
def edgeY (u : Front) (k : Tilt) := read (u.Z k) (u.K u.S)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem first_eq (k : Tilt) :
    first u k = smoothPart u k + read (u.r k) Borel.origin + edgeY u k -
      shoulder u k - tiltSlack u k + lawDouble u k := by
  have E := congrArg (read u.hT) (slope_eq u k d.even)
  rw [slopeDebt,Affine.add,supported_read (f := u.hT) u.primal,
    supported_read (f := u.hT) u.primal,lower_eq] at E
  change read (mean k.K (lowWave u)) u.H + _ = read (slope u k) u.H at E
  rw [linear_split,displacement,tilted,edgeY,shoulder,← E,tiltSlack,frontP]
  ring

theorem shoulder_point (k : Tilt) {x : ℝ} (h : x ∈ Icc u.b 1) :
    3.13*(mean k.K (prob u)).val x ≤ (slope u k).val x := by
  rw [slope_at u k h]
  obtain ⟨l,m,_⟩ := tilt_band d k h
  have P : 0 ≤ (mean k.K (prob u)).val x := by
    rw [mean_apply]
    exact integral_nonneg fun _ ↦ prob_nonneg u _
  have W : 0 ≤ Borel.weight u.b x := by unfold Borel.weight; positivity
  rcases le_or_gt (x-u.b) 0.16 with a|a
  · have w : Borel.weight u.b x ≤ 0.105 := by
      unfold Borel.weight
      linarith only [exp_le_exp.mpr (show 4*(x-u.b) ≤ 4*0.16 by linarith only [a]),
        Wide.br1600.up.2]
    linarith only [l,P,mul_le_mul_of_nonneg_left m W,mul_le_mul_of_nonneg_right w P]
  have p : (mean k.K (prob u)).val x = 0 := by
    rw [mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [k.band] with s hs using prob_off d (by linarith only [a,hs.2])
  rw [p,mul_zero] at m l ⊢
  exact add_nonneg l (mul_nonneg W m)

omit d in
theorem y_read (k : Tilt) : edgeY u k = read (mean u.law (u.Z k)) u.S := by
  rw [edgeY,Front.K,← read_right]
  rfl

theorem edgeY_cap (k : Tilt) :
    |edgeY u k| ≤ 4.48*(moment k + 2*u.V) := by
  have g : read u.Y u.S = 0 := by
    rw [← slice_base]
    exact sigma_slice_zero d _ (y_bounds d).left le_rfl
  have E := Y_mean d k u.S (C := 1.28*7) (B := 0) (by
    intro t ht
    rw [Shift.second,zero_add,zero_sub,slice_base,g,mul_zero,sub_zero,add_zero]
    exact sigma_band d (y_bounds d).left (fun x q ↦
      (y_bounds d).size _ ⟨q.1,q.2.trans (by norm_num)⟩) ht)
  rw [← y_read,g,sub_zero] at E
  linarith only [E]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.first_eq
#check @Reserve.shoulder_point
#check @Reserve.edgeY_cap
#print axioms Reserve.first_eq
#print axioms Reserve.shoulder_point
#print axioms Reserve.edgeY_cap
