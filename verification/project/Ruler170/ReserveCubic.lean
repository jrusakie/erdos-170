module

public import Ruler170.ReserveYoung

/-! La lectura de Y contra la autocorrelación de p se limita a [0,05,1]. -/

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

theorem pp_window {s : ℝ} (h : |s| ≤ 0.11) :
    (Borel.slice (pp u) u.Y).val s =
      ∫ x in Ioc (0.05:ℝ) 1, u.eta.val x * (shift s u.Y).val x := by
  rw [← left_read,pp,← u.eta_eq,signed_read]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  rcases le_or_gt x 0.05 with p|p
  · change u.eta.val x * u.Y.val (x-s) = 0
    rw [(y_bounds d).left _ (by linarith only [p,(abs_le.mp h).1,(begin_bound d).1]),mul_zero]
  have e : 1 < x := lt_of_not_ge (fun q ↦ hx ⟨p,q⟩)
  rw [Wide.eta_eq,far_zero u.slope u.slope (by linarith only [e,AtZero.start d]),zero_mul]

theorem cubic_shift {s : ℝ} (h : |s| ≤ 0.11) :
    |(Borel.slice (pp u) u.Y).val s| ≤ 12.5375 - 26.4*s + 105.6*s^2 := by
  rw [pp_window d h]
  refine (flux_young _ _).trans ?_
  have h4 := Wide.four d
  have E := mul_le_mul_of_nonneg_left h4.response (exp_pos (-4*s)).le
  have H := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |-4*s| ≤ 1 by
    rw [abs_mul]
    norm_num
    linarith only [h]))).2
  linarith only [flux_translated d h,E,H,h4.autocorr]

theorem third_other {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    |read (u.Z k) (pp u)| ≤ 12.56 := by
  have E := compress k.symm probReal_univ (Borel.good (Borel.slice (pp u) u.Y))
    (k_int k (by fun_prop : Continuous (fun s : ℝ ↦ 25.075+211.2*s^2))) 0 (by
      filter_upwards [k.band] with s hs
      have t := abs_le.mpr hs
      rw [mul_zero,sub_zero]
      have q := cubic_shift d (s := -s) (by rwa [abs_neg])
      exact (abs_add_le ..).trans (by linarith only [cubic_shift d t,q]))
  rw [sub_zero,integral_add (integrable_const _) (k_int k (by fun_prop)),
    integral_const,probReal_univ,one_smul,integral_const_mul] at E
  have H := h.top (law_pos d)
  unfold Gap.moment at H
  rw [Front.Z,read_mean]
  linarith only [E,H,r]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.pp_window
#check @Reserve.cubic_shift
#check @Reserve.third_other
#print axioms Reserve.pp_window
#print axioms Reserve.cubic_shift
#print axioms Reserve.third_other
