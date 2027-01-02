module

public import Ruler170.ReserveTwoAtoms

/-! Un solo signo del filtro puede atravesar el borde para cada diferencia de la ley. -/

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

theorem bill_double (k : Tilt) {t : ℝ} (ht : |t| ≤ 0.1) :
    |(u.Z k - mean k.H (acting u.b u.pT)).val t| ≤ 4.2e9*mFour k.K*t^4 := by
  refine (double_toll u k t).trans ?_
  have h := upper_symmetric k.symm (toll_good u t)
    (k_int k (by fun_prop : Continuous (fun s : ℝ ↦ 4.2e9*s^4*t^4))) (by
      filter_upwards [k.band] with s hs
      have m := (begin_bound d).1
      have g := (abs_le.mp ht).2
      rcases le_total 0 s with e|e
      · rw [toll_zero d (t := t) (s := s) (by linarith only [m,g,e]),zero_add]
        have v := toll_cap d (s := -s) (by rw [abs_neg]; exact abs_le.mpr hs) ht
        linarith only [v]
      rw [toll_zero d (t := t) (s := -s) (by linarith only [m,g,e]),add_zero]
      linarith only [toll_cap d (abs_le.mpr hs) ht])
  rwa [integral_mul_const,integral_const_mul] at h

theorem kk_abs (f : Test) {c : ℝ} (h : ∀ t, |t| ≤ 0.1 → |f.val t| ≤ c*t^4) :
    |read f u.KK| ≤ c*(2*mFour u.law + 24*u.V^2) := by
  have H := kk_fourth d (-f) (c := c) (fun t ht ↦ (neg_le_abs _).trans (h t ht))
  rw [neg_read] at H
  exact abs_le.mpr ⟨neg_le.mp H,kk_fourth d f (fun t ht ↦ (le_abs_self _).trans (h t ht))⟩

theorem lawDouble_cap {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    |lawDouble u k| ≤ 2.25*u.V := by
  rw [lawDouble,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have p := law_pos d
  have T : 2*mFour u.law + 24*u.V^2 ≤ 0.010390*u.V :=
    by linarith only [law_four d,mul_le_mul_of_nonneg_right r p,p]
  have J := kk_abs d _ (fun _ e ↦ bill_double d k e)
  have C : 4.2e9*mFour k.K ≤ 33600000*u.V := by linarith only [h.four]
  have P : 0 ≤ 2*mFour u.law + 24*u.V^2 :=
    add_nonneg (mul_nonneg (by norm_num) (fourth_nonneg _)) (by positivity)
  have E := J.trans (mul_le_mul C T P (by positivity))
  have U := pow_le_pow_left₀ (show 0 ≤ u.A by linarith only [d.A.1]) d.A.2 2
  refine (mul_le_mul_of_nonneg_left E (sq_nonneg u.A)).trans ?_
  refine (mul_le_mul_of_nonneg_right U (by positivity : 0 ≤ 33600000*u.V * (0.010390*u.V))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right r p,p]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.bill_double
#check @Reserve.kk_abs
#check @Reserve.lawDouble_cap
#print axioms Reserve.bill_double
#print axioms Reserve.kk_abs
#print axioms Reserve.lawDouble_cap
