module

public import Ruler170.ReserveSmooth

/-! El adjunto contra p trasladada y la normalización exacta en cero. -/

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

theorem hp_back {t : ℝ} (h : t ∈ Icc (0:ℝ) 0.16) :
    (Borel.slice (Borel.corr u.H u.P) u.W).val (-t) =
      -1 - u.a*(Borel.slice u.P u.W).val (-t) := by
  obtain ⟨_,Q⟩ := d.stationary
  have P : read (fixed 1) u.P = -1 := by
    rw [Front.P,signed_read]
    simpa only [fixed_val,mul_one] using d.variation.total Q
  rw [over_right,← left_read,← left_read,← P,← read_smul,← read_sub,Front.P,signed_read,signed_read]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change u.p x * (right u.H u.W).val (x- -t) = u.p x * (1-u.a*u.W.val (x- -t))
  by_cases a : x ∈ Icc u.b 1
  · refine congrArg (u.p x * ·) ?_
    have E := (extended d).adjoint (x- -t)
      ⟨by linarith only [a.1,h.1],by linarith only [a.2,h.2]⟩
    rw [show (right u.H u.W).val (x- -t) = ∫ y, u.h y * u.W.val (x- -t-y) from
      AtZero.low_eval (f := u.hT) u.primal.integrable u.W (x- -t)]
    linarith only [E]
  rw [u.slope.off _ a,zero_mul,zero_mul]

theorem normalized : read u.W u.H = 1 := by
  have E := hp_back d (t := 0) ⟨le_rfl,by norm_num⟩
  rw [neg_zero,slice_base,slice_base] at E
  have F := congrArg (fun f ↦ read f (Borel.corr u.H u.P))
    (branches (extended d).even (w_hole d (by rw [abs_zero]; exact AtZero.start d)))
  rw [read_add,← Borel.exchange u.P u.H] at F
  have T := AtZero.tangent_null d (AtZero.positive u) (by
    intro x h
    change (Ioi 0).indicator u.W.val x = 0
    by_cases q : 0 < x
    · rw [indicator_of_mem q,w_hole d (by rwa [abs_of_pos q])]
    rw [indicator_of_notMem q])
  have H : read (AtZero.positive u) u.H = read u.W u.H :=
    AtZero.restrict_positive (AtZero.start d) u.primal
  have P : read (AtZero.positive u) u.P = read u.W u.P :=
    AtZero.restrict_positive (AtZero.start d) u.slope
  rw [AtZero.tangent,Affine.add,Affine.add,Affine.scale,H,P,Affine.add,AtZero.positive] at T
  linarith only [E,F,T]

theorem origin_eq (k : Tilt) :
    read (u.r k) Borel.origin = 1 - ∫ s, (Borel.slice u.H u.W).val s ∂k.K := by
  rw [at_origin,Front.r,Front.F,Switch.plus,Switch.smul,Switch.zero,right_U d k,
    sub_val,fixed_val,add_val,scale_val,U_zero d k (by norm_num),mul_zero,zero_add,slice_base,
    Front.U,read_mean]

theorem origin_cap (k : Tilt) :
    |read (u.r k) Borel.origin| ≤ 11.865*moment k := by
  have E := compress k.symm probReal_univ (Borel.good (Borel.slice u.H u.W))
    (k_int k (by fun_prop : Continuous (fun z : ℝ ↦ 23.73*z^2))) 1 (by
      filter_upwards [k.band] with z h
      have F := hw_second d (x := 0) (z := z) (by
        rw [abs_zero,zero_add]
        exact (abs_le.mpr h).trans (by norm_num))
      rwa [Shift.second,zero_add,zero_sub,slice_base,normalized d] at F)
  rw [origin_eq d,abs_sub_comm]
  rw [integral_const_mul] at E
  unfold Gap.moment
  linarith only [E]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.hp_back
#check @Reserve.normalized
#check @Reserve.origin_eq
#check @Reserve.origin_cap
#print axioms Reserve.hp_back
#print axioms Reserve.normalized
#print axioms Reserve.origin_eq
#print axioms Reserve.origin_cap
