module

public import Ruler170.ReserveMain

/-! Centrado del saldo, con la paridad de la correlación y la ecuación adjunta en el origen. -/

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



def delta (u : Front) (r : X) := Borel.slice r u.W - fixed (read u.W r)

theorem shift_zero (f : Test) : shift 0 f = f :=
  Subtype.ext (funext fun x ↦ congrArg f.val (sub_zero x))

theorem delta_at (u : Front) (r : X) (x : ℝ) :
    (delta u r).val x = read (shift x u.W) r - read u.W r := rfl

theorem delta_zero (u : Front) (r : X) : (delta u r).val 0 = 0 := by
  rw [delta_at,shift_zero,sub_self]

theorem delta_even {u : Front} (e : Extended u) {r : X} (h : flip r = r) (x : ℝ) :
    (delta u r).val (-x) = (delta u r).val x := by
  have E : rev (shift x u.W) = shift (-x) u.W := by
    refine Subtype.ext (funext fun t ↦ ?_)
    change u.W.val (-t-x) = u.W.val (t- -x)
    rw [show -t-x = -(t- -x) by ring,e.even]
  rw [delta_at,delta_at,← E,← reverse_read,h]

theorem double_zero {u : Front} (e : Extended u) {t : ℝ} (h : t ∈ Icc (-0.2:ℝ) 0) :
    read (shift t u.W) (pair u) = read (fixed 1) u.H - u.a*read (shift t u.W) u.H := by
  rw [pair,← read_right,← read_smul,← read_sub,Front.H,signed_read,signed_read]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : x ∈ Icc u.b 1
  · have L := e.adjoint (x-t) ⟨by linarith only [a.1,h.2],by linarith only [a.2,h.1]⟩
    have F : (right (signed u.h u.primal.integrable) (shift t u.W)).val x =
        ∫ y, u.h y * (shift t u.W).val (x-y) :=
      AtZero.low_eval (f := u.hT) u.primal.integrable _ _
    rw [F,sub_val,scale_val,fixed_val]
    refine congrArg (u.h x * ·) ?_
    change (∫ y, u.h y * u.W.val (x-y-t)) = 1-u.a*u.W.val (x-t)
    simp_rw [sub_right_comm x _ t]
    linarith only [L]
  rw [u.primal.off x a,zero_mul,zero_mul]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem w_slack : read u.W u.S = 0 := by
  have e := extended d
  have n : u.W.val 0 = 0 :=
    e.offW 0 (fun h ↦ (AtZero.start d).not_ge (by rw [abs_zero] at h; exact h.1))
  have a : read (rising u.W) u.S = 0 := by
    apply AtZero.slack d
    intro x h
    change (Ioi 0).indicator u.W.val x = 0
    by_cases q : 0 < x
    · rw [indicator_of_mem q,e.offW x (fun p ↦ h.not_ge (by rw [abs_of_pos q] at p; exact p.1))]
    rw [indicator_of_notMem q]
  have E := congrArg (fun f ↦ read f u.S) (branches e.even n)
  rw [read_add,← reverse_read,AtZero.slack_even,a,add_zero] at E
  exact E.symm

theorem initial_cancellation :
    read u.W (joint u) - read u.W (pair u)/2 = read (fixed 1) u.H := by
  have E := w_slack d
  rw [Front.S,Affine.minus,Affine.add,Affine.scale,Affine.add,reverse_read,rev_eq (extended d).even] at E
  have F := double_zero (extended d) (t := 0) ⟨by norm_num,le_rfl⟩
  rw [shift_zero,pair] at F
  rw [joint,pair,Affine.add,Affine.scale]
  linarith only [E,F]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.delta_even
#check @Reserve.double_zero
#check @Reserve.w_slack
#check @Reserve.initial_cancellation
#print axioms Reserve.delta_even
#print axioms Reserve.double_zero
#print axioms Reserve.w_slack
#print axioms Reserve.initial_cancellation
