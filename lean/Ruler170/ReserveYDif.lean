module

public import Ruler170.ReserveBilinear

/-! El salto de la respuesta en b solo genera un término lineal si el otro factor no se anula. -/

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


open Stationary.Solution

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem slice_Y {g : ℝ → ℝ} {M L z : ℝ} (P : Piece u.b g) (p : 0 ≤ z)
    (r : z ≤ 0.16) (t : Stationary.size (inc g z) ≤ L*z) (n : 0 ≤ M)
    (s : ∀ y, y < u.b → |g (y+z)| ≤ M) :
    |Shift.second (Borel.slice (signed g P.integrable) u.Y).val 0 z| ≤
      L*96*z^2 + M*7*z := by
  have I := (inc_piece P p).integrable.abs.mul_const (96*z)
  have J := strip_int (u.b-z) u.b (M*7)
  refine (distribute_bound P.integrable _ 0 z (I.add J) ?_).trans ?_
  · intro y
    rw [Pi.add_apply,sub_zero]
    have N := strip_pos (l := u.b-z) (u := u.b) (mul_nonneg n (by norm_num : (0:ℝ) ≤ 7)) y
    by_cases h : y ∈ Icc (u.b-z) 1
    · rcases le_or_gt u.b y with q|q
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
          (Y_step d p q (by linarith only [h.2,r])) (abs_nonneg _)) N
      refine le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) (by positivity)) ?_
      rw [strip,indicator_of_mem (show y ∈ Icc (u.b-z) u.b from ⟨h.1,q.le⟩),
        inc,inc,P.off y (fun e ↦ q.not_ge e.1),(y_bounds d).left y q,sub_zero,sub_zero]
      exact mul_le_mul (s y q) ((y_bounds d).size _
        ⟨by linarith only [h.1],by linarith only [q,r,(begin_bound d).2]⟩)
          (abs_nonneg _) n
    rw [inc_off P p h,abs_zero,zero_mul,zero_mul,zero_add]
    exact N
  rw [integral_add' I J,integral_mul_const,strip_eval (sub_le_self _ p)]
  unfold Stationary.size at t
  linarith only [mul_le_mul_of_nonneg_right t p]

theorem yh_second {z : ℝ} (r : |z| ≤ 0.16) :
    |Shift.second (Borel.slice u.H u.Y).val 0 z| ≤ 364.6*z^2 := by
  obtain ⟨_,S⟩ := d.stationary
  rw [← Shift.second_abs]
  refine (slice_Y d u.primal (abs_nonneg z) r (h_shift d (abs_nonneg _))
    (show 0 ≤ 8.2*|z| by positivity) ?_).trans_eq ?_
  · intro y hy
    have H := Shift.h_left S (le_add_of_nonneg_right (a := y) (abs_nonneg z))
      (by linarith only [hy,r,(begin_bound d).2])
    rwa [u.primal.off y (fun e ↦ hy.not_ge e.1),sub_zero,add_sub_cancel_left] at H
  ring_nf
  rw [sq_abs]

theorem yp_second {z : ℝ} (r : |z| ≤ 0.16) :
    |Shift.second (Borel.slice u.P u.Y).val 0 z| ≤ 2304*z^2 + 36.988*|z| := by
  obtain ⟨_,S⟩ := d.stationary
  rw [← Shift.second_abs]
  exact (slice_Y d u.slope (abs_nonneg z) r (p_shift d (abs_nonneg _))
    (show (0:ℝ) ≤ 5.284 by norm_num) (fun _ _ ↦ S.p_top d.variation _)).trans_eq (by
      rw [sq_abs]; ring)

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.slice_Y
#check @Reserve.yh_second
#check @Reserve.yp_second
#print axioms Reserve.slice_Y
#print axioms Reserve.yh_second
#print axioms Reserve.yp_second
