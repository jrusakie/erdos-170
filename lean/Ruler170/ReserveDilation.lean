module

public import Ruler170.ReserveAbsolute

/-! Identidad de duplicación de la autocorrelación en términos de tres incrementos. -/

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


theorem shift_twice (f : Test) (s t : ℝ) :
    shift s (shift t f) = shift (s+t) f :=
  Subtype.ext (funext fun x ↦ congrArg f.val (sub_sub x s t))

theorem right_translate (r : X) (f : Test) (t : ℝ) :
    shift t (right r f) = right r (shift t f) := by
  apply Subtype.ext
  funext x
  change (right r f).val (x-t) = _
  rw [← right_read,← right_read]
  have E : mirrorAt (x-t) f = mirrorAt x (shift t f) := by
    refine Subtype.ext (funext fun y ↦ ?_)
    rw [mirrorAt_apply,mirrorAt_apply]
    exact congrArg f.val (sub_right_comm x t y)
  rw [E]

theorem front_translate (u : Front) (f : Test) (t : ℝ) :
    read (shift t f) u.H - read f u.H =
      ∫ x, (u.h (x+t)-u.h x)*f.val x := by
  have I := u.primal.integrable.comp_add_right t
  rw [Front.H,signed_read,signed_read,
    ← integral_add_right_eq_self (fun x ↦ u.h x * (shift t f).val x) t]
  change (∫ x, u.h (x+t) * f.val (x+t-t)) - _ = _
  simp only [add_sub_cancel_right,sub_mul]
  rw [integral_sub (Borel.product I f) (Borel.product u.primal.integrable f)]

theorem pair_double {u : Front} (e : Extended u) (t : ℝ) :
    (delta u (pair u)).val (2*t) - 4*(delta u (pair u)).val t =
      ∫ x, (u.h (x+t)-u.h x)*Shift.second (right u.H u.W).val x t := by
  simp_rw [← zig_val]
  rw [← front_translate,zig,_root_.map_sub,_root_.map_add,_root_.map_smul,
    shift_twice,shift_twice,add_neg_cancel,shift_zero,← two_mul]
  have E := pair_even e t
  rw [delta_at,delta_at] at E
  simp only [read_sub,read_add,read_smul,right_translate,read_right,delta_at,pair]
  rw [pair] at E
  linarith only [E]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.right_translate
#check @Reserve.front_translate
#check @Reserve.pair_double
#print axioms Reserve.right_translate
#print axioms Reserve.front_translate
#print axioms Reserve.pair_double
