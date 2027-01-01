module

public import Ruler170.ReserveJoint

/-! Suelo del coeficiente cuadrático y primera contribución al cúbico. -/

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

theorem Y_mean (k : Tilt) (w : X) {C B : ℝ}
    (H : ∀ t : ℝ, |t| ≤ 0.16 → |Shift.second (Borel.slice w u.Y).val 0 t| ≤ C*t^2+B) :
    2 * |read (mean u.law (u.Z k)) w - read u.Y w| ≤ C*(moment k + 2*u.V)+B := by
  let f := Borel.slice w u.Y
  have E := compress k.symm probReal_univ (sums_good u.law f)
    (k_int k (by fun_prop : Continuous (fun s : ℝ ↦ C*(s^2+2*u.V)+B))) (f.val 0) (by
      filter_upwards [k.band] with s h
      exact inner_diff d f (abs_le.mpr h) H)
  rw [integral_add (k_int k (by fun_prop)) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add (k_int k (by fun_prop)) (integrable_const _),
    integral_const,probReal_univ,one_smul] at E
  rw [Front.Z,Means.exchange,read_mean]
  simp_rw [slice_mean]
  unfold f at E
  rwa [slice_base] at E

variable {k : Tilt}

theorem second_floor (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    2.21 ≤ second u k := by
  have F := Y_mean d k u.H (C := 364.6) (B := 0)
    (fun t ht ↦ by rw [add_zero]; exact yh_second d ht)
  have L := (anchor_rows d).1
  unfold anchor at L
  rw [second_eq k d]
  linarith only [L,center_payment d k,boundary_nonpos d k,h.top (law_pos d),r,
    (abs_le.mp (pp_mean (k := k) d)).1,
    (neg_le_abs (read (mean u.law (u.Z k)) u.H - read u.Y u.H)),F]

theorem third_linear (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    |read (mean u.law (u.Z k)) u.P| ≤ 9.66 := by
  have F := Y_mean d k u.P (C := 3521) (B := 0.282) (fun t ht ↦ by
    refine (yp_second d ht).trans ?_
    have N := sq_nonneg (|t|-0.0152)
    rw [sub_sq,sq_abs] at N
    linarith only [N,abs_nonneg t,sq_nonneg t])
  have L := abs_sub_le (read (mean u.law (u.Z k)) u.P) (read u.Y u.P) 0
  simp only [sub_zero] at L
  linarith only [F,h.top (law_pos d),r,(anchor_rows d).2,
    L]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.Y_mean
#check @Reserve.second_floor
#check @Reserve.third_linear
#print axioms Reserve.Y_mean
#print axioms Reserve.second_floor
#print axioms Reserve.third_linear
