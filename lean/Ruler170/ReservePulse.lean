module

public import Ruler170.ReserveThird

/-! En el extremo 1 la segunda diferencia se integra sin atravesar el pico. -/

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


theorem zig_integral (f : Test) (s t z : ℝ) :
    (∫ x in s..t, Shift.second f.val x z) =
      (∫ x in s+z..t+z, f.val x) + (∫ x in s-z..t-z, f.val x)
        - 2*∫ x in s..t, f.val x := by
  have I (r : Test) : IntervalIntegrable r.val volume s t :=
    ⟨(Borel.good _).integrable _,(Borel.good _).integrable _⟩
  have A : IntervalIntegrable (fun x ↦ f.val (x+z)) volume s t := by
    simpa only [← sub_neg_eq_add] using
      (show IntervalIntegrable (fun x ↦ f.val (x- -z)) volume s t from I (shift (-z) f))
  have B : IntervalIntegrable (fun x ↦ f.val (x-z)) volume s t := I (shift z f)
  unfold Shift.second
  rw [intervalIntegral.integral_sub (A.add B) ((I f).const_mul _),
    intervalIntegral.integral_add A B,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_sub_right]

theorem pulse_double (u : Front) (t : ℝ) :
    pulse u (2*t) - 4*pulse u t = (∫ x in (1:ℝ)..1+t, Shift.second u.W.val x t) -
      ∫ x in (1-t)..1, Shift.second u.W.val x t := by
  have I (r s : ℝ) : IntervalIntegrable u.W.val volume r s :=
    ⟨(Borel.good _).integrable _,(Borel.good _).integrable _⟩
  rw [zig_integral,zig_integral,add_sub_cancel_right,sub_add_cancel,
    show 1+t+t = 1+2*t by ring,show 1-t-t = 1-2*t by ring,pulse,pulse,
    ← intervalIntegral.integral_add_adjacent_intervals (I 1 (1+t)) (I _ (1+2*t)),
    ← intervalIntegral.integral_add_adjacent_intervals (I (1-2*t) (1-t)) (I _ 1)]
  ring

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem end_curve {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 0.01) (hx : x ∈ Icc (1-t) (1+t)) :
    |Shift.second u.W.val x t| ≤ 50*t^2 := by
  have B := begin_bound d
  have R (y : ℝ) (p : y ∈ Icc (0.9:ℝ) 1.1) :
      u.a*u.W.val y + (right u.H u.W).val y = 1 := by
    have c : (right u.H u.W).val y = ∫ s, u.h s*u.W.val (y-s) :=
      AtZero.low_eval (f := u.hT) u.primal.integrable _ _
    rw [c]
    exact (extended d).adjoint y ⟨by linarith only [B.2,p.1],by linarith only [p.2]⟩
  have E := Shift.left_second d (x := x) (z := t)
    ⟨by linarith only [hx.1,ht.2],by linarith only [hx.2,ht.2]⟩
    (by rw [abs_of_nonneg ht.1]; linarith only [ht.2])
  rw [Wide.Kink.outside _ _ _ (by
    rw [abs_of_nonneg ht.1]
    intro h
    linarith only [h.2,B.1,ht.2,hx.1]),mul_zero,add_zero] at E
  obtain ⟨w,Q⟩ := d.stationary
  have l : 0.6 ≤ u.a := by linarith only [(abs_le.mp Q.1.atom).1]
  have r : u.a * Shift.second u.W.val x t = -Shift.second (right u.H u.W).val x t := by
    unfold Shift.second
    linarith only [R (x+t) (by constructor <;> linarith only [hx.1,hx.2,ht.1,ht.2]),
      R (x-t) (by constructor <;> linarith only [hx.1,hx.2,ht.1,ht.2]),
      R x (by constructor <;> linarith only [hx.1,hx.2,ht.2])]
  have h := congrArg abs r
  rw [abs_mul,abs_of_pos Q.1.atom_pos,abs_neg] at h
  linarith only [E,h,mul_le_mul_of_nonneg_right l (abs_nonneg (Shift.second u.W.val x t))]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.zig_integral
#check @Reserve.pulse_double
#check @Reserve.end_curve
#print axioms Reserve.zig_integral
#print axioms Reserve.pulse_double
#print axioms Reserve.end_curve
