module

public import Ruler170.ReserveMoveH

/-! Control de la respuesta en la franja ampliada y de su versión centrada a través de b. -/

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



variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem zeta_step {x z : ℝ} (p : 0 ≤ z) (l : 0 ≤ x) (r : x+z ≤ 1.16) :
    |inc u.zeta.val z x| ≤ 53*z := by
  have B (s : ℝ) (_ : |s| ≤ 1) : |(rev u.Y+u.Y).val s| ≤ 9 := by
    change |u.Y.val (-s)+u.Y.val s| ≤ 9
    rcases le_total 0 s with e|e
    · rw [(y_bounds d).left _ (by linarith only [e,AtZero.start d]),zero_add]
      exact Y_all d _
    rw [(y_bounds d).left s (by linarith only [e,AtZero.start d]),add_zero]
    exact Y_all d _
  have E := h_convolution d p l r _ (by norm_num) B
  rw [← both_as_right] at E
  have H := kappa_step d p l r
  unfold inc Front.zeta
  rw [sub_val,sub_val,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  unfold inc at E H
  linarith only [E,H,p]

theorem center_step {x z : ℝ} (p : 0 ≤ z) (r : x+z ≤ 1.16) :
    |inc u.Z₁.val z x| ≤ 53*z := by
  rw [inc,Front.Z₁,centered _ (by linarith only [r]),centered _ (by linarith only [p,r])]
  by_cases e : x+z < u.b
  · rw [ite_eq_left e,ite_eq_left (show x < u.b by linarith only [e,p]),sub_self,abs_zero]
    positivity
  rw [ite_eq_right e]
  split
  · next h =>
    have E := zeta_step d (x := u.b) (z := x+z-u.b) (by linarith only [e]) (AtZero.start d).le
      (by linarith only [r])
    rw [inc,add_sub_cancel] at E
    rw [sub_zero]
    linarith only [E,h]
  · next h =>
    rw [sub_sub_sub_cancel_right]
    exact zeta_step d p ((AtZero.start d).le.trans (le_of_not_gt h)) r

theorem Y_step {x z : ℝ} (p : 0 ≤ z) (l : u.b ≤ x) (r : x+z ≤ 1.16) :
    |inc u.Y.val z x| ≤ 96*z := by
  have a : u.a * inc u.Y.val z x = inc u.W.val z x + inc u.zeta.val z x := by
    unfold inc Front.zeta
    rw [sub_val,sub_val]
    linarith only [(extended d).response x ⟨l,by linarith only [p,r]⟩,
      (extended d).response (x+z) ⟨by linarith only [l,p],by linarith only [r]⟩]
  have C := mul_le_mul_of_nonneg_right (atom_band d).1 (abs_nonneg (inc u.Y.val z x))
  rw [← abs_of_pos (show 0 < u.a by linarith only [(atom_band d).1]),← abs_mul,a] at C
  linarith only [C.trans (abs_add_le ..),adj_step d p l r,
    zeta_step d p ((AtZero.start d).le.trans l) r,p]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.zeta_step
#check @Reserve.center_step
#check @Reserve.Y_step
#print axioms Reserve.zeta_step
#print axioms Reserve.center_step
#print axioms Reserve.Y_step
