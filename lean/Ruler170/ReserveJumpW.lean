module

public import Ruler170.ReserveShoulder

/-! Segunda diferencia del cruce h y W, conservando el salto en b. -/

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



open Gap Stationary.Solution

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem w_jump_value : |u.W.val u.b| ≤ 0.162 := by
  obtain ⟨w,S⟩ := d.stationary
  have E := Shift.knot d S
  have B := begin_bound d
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change |S.extension.val u.b| ≤ _
  rw [S.extension_on (by linarith only [B.1]) (by linarith only [B.2]),
    abs_of_nonneg (S.w_box _).1]
  exact E

theorem jump_interval {x z : ℝ}
    (l : 0 ≤ x) (r : x+z ≤ 1.16) (g : x < u.b) (a : u.b ≤ x+z) :
    |inc u.W.val z x| ≤ 7*z+0.162 := by
  have j := adj_step d (x := u.b) (z := x+z-u.b) (sub_nonneg.mpr a) le_rfl
    (by linarith only [r])
  rw [inc,add_sub_cancel] at j
  rw [inc,w_hole d (x := x) (by rwa [abs_of_nonneg l]),sub_zero]
  linarith only [j,g,w_jump_value d,abs_sub_abs_le_abs_sub (u.W.val (x+z)) (u.W.val u.b)]

theorem joint_inc {x z : ℝ} (p : 0 ≤ z) (m : |x|+z ≤ 0.16) (y : ℝ) :
    |inc u.h z y| * |inc u.W.val z (y-x)| ≤
      |inc u.h z y| * (7*z) + strip (x+u.b-z) (x+u.b) (8.2*z*0.162) y := by
  have n := strip_pos (l := x+u.b-z) (u := x+u.b) (by positivity : 0 ≤ 8.2*z*0.162) y
  by_cases a : y ∈ Icc (u.b-z) 1
  · have l : 0 ≤ y-x := by linarith only [a.1,(begin_bound d).1,m,le_abs_self x]
    have r : y-x+z ≤ 1.16 := by linarith only [a.2,m,neg_le_abs x]
    rcases le_or_gt u.b (y-x) with b|b
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (adj_step d p b r) (abs_nonneg _)) n
    rcases le_or_gt u.b (y-x+z) with t|t
    · obtain ⟨_,S⟩ := d.stationary
      have H : |inc u.h z y| ≤ 8.2*z := by
        simpa only [inc,add_sub_cancel_left] using Shift.h_left S (x := y)
          (le_add_of_nonneg_right p) (by linarith only [b,m,le_abs_self x,(begin_bound d).2])
      rw [strip,indicator_of_mem (show y ∈ Icc (x+u.b-z) (x+u.b) from
        ⟨by linarith only [t],by linarith only [b]⟩)]
      linarith only [H,mul_le_mul_of_nonneg_left (jump_interval d l r b t)
        (abs_nonneg (inc u.h z y))]
    have e : inc u.W.val z (y-x) = 0 := by
      rw [inc,w_hole d (by rwa [abs_of_nonneg (add_nonneg l p)]),
        w_hole d (by rwa [abs_of_nonneg l]),sub_zero]
    rw [e,abs_zero,mul_zero]
    exact add_nonneg (by positivity) n
  rw [inc_off u.primal p a,abs_zero,zero_mul,zero_mul,zero_add]
  exact n

theorem hw_second {x z : ℝ} (m : |x|+|z| ≤ 0.16) :
    |Shift.second (Borel.slice u.H u.W).val x z| ≤ 23.73*z^2 := by
  rw [← Shift.second_abs]
  have p := abs_nonneg z
  have I := (inc_piece u.primal p).integrable.abs.mul_const (7*|z|)
  have J := strip_int (x+u.b-|z|) (x+u.b) (8.2*|z| * 0.162)
  refine (distribute_bound u.primal.integrable u.W x |z| (I.add J) (joint_inc d p m)).trans ?_
  rw [integral_add' I J,integral_mul_const,strip_eval (sub_le_self _ p)]
  have E := h_shift d p
  unfold Stationary.size at E
  rw [← sq_abs z]
  linarith only [mul_le_mul_of_nonneg_right E p,sq_nonneg |z|]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.w_jump_value
#check @Reserve.joint_inc
#check @Reserve.hw_second
#print axioms Reserve.w_jump_value
#print axioms Reserve.joint_inc
#print axioms Reserve.hw_second
