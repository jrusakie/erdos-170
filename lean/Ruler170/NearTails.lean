module

public import Ruler170.NearHead

/-! Transferencia del error de los perfiles a los dos términos trasladados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


theorem scale_err {t x y : ℝ} (p : t ∈ Icc (0.105:ℝ) 0.355)
    (a : |x-y| ≤ 0.00017) (e : |y| ≤ 3) :
    |exp (-2*t)*x - ev expRow t*y| ≤ 0.000171 := by
  have H : |exp (-2*t)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    linarith only [p.1]
  rw [show exp (-2*t)*x - ev expRow t*y =
    exp (-2*t)*(x-y)+(exp (-2*t)-ev expRow t)*y by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul H a (abs_nonneg _) zero_le_one)
    (mul_le_mul (dec_bound p) e (abs_nonneg _) (by norm_num))).trans (by norm_num)

variable {u : Front} {s : Setup} {t x : ℝ}

theorem Data.fall (d : Data u s) (p : t ∈ Icc (0.105:ℝ) 0.355) (h : x ∈ window) :
    |fall u t x - left s t x| ≤ 0.00018 + 30*strip u.b (x-t) := by
  rcases le_or_gt u.b (x-t) with a|a
  · have H := d.pair.first (x-t) ⟨by linarith only [d.levels.start,a],
      by linarith only [p.1,h.2]⟩
    have V := scale_err p H.1 H.2
    have W := d.weights h
    have C : |(levelN s.high:ℝ)/denom| ≤ 0.21 := by
      cases s.high <;> norm_num [levelN,denom]
    have K := step_err d (z := x-t) d.levels.jump C W.down
      ((abs_of_nonneg (em_nn u x)).trans_le W.downCap)
    have E : exp (-2*t)*φ u (x-t) =
        em u x * (u.adjusted.val (x-t)-u.adjusted.val u.b) := by
      rw [φ,← mul_assoc,left_ratio,Law.flatLeft,sub_val,scale_val,Law.jump_value,ite_eq_left a,
        mul_one,em]
    rw [E,abs_le] at V
    rw [ite_eq_left a,abs_le] at K
    rw [NearPrice.fall,left,ite_eq_left a,abs_le]
    unfold em at *
    constructor <;> linarith only [V.1,V.2,K.1,K.2,strip_nn u.b (x-t)]
  have l := a.trans_le d.pair.knot
  rw [NearPrice.fall,left,ite_eq_right a.not_ge,ite_eq_right l.not_ge,Shape.val,
    ite_eq_left l,d.early]
  have z : ev [] (x-t) = 0 := by simp [ev,Enclose.eval]
  rw [z,mul_zero,sub_zero,sub_self,abs_zero]
  have := strip_nn u.b (x-t)
  positivity

theorem Data.rise (d : Data u s) (p : t ∈ Icc (0.105:ℝ) 0.355)
    (h : x ∈ window) (a : b₀ ≤ x+t) :
    |rise u t x - right s t x| ≤ 0.00019 := by
  rcases le_or_gt (x+t) 1 with r|r
  · have B : 0.16 ≤ b₀ := by norm_num [b₀]
    have H := d.pair.second (x+t) ⟨by linarith only [B,a],by linarith only [r]⟩
    have T : strip u.b (x+t) = 0 :=
      indicator_of_notMem (show x+t ∉ Ico u.b b₀ from fun y ↦ y.2.not_ge a) _
    rw [T,add_zero] at H
    have V := scale_err p H.1 (H.2.trans (by norm_num))
    have W := d.weights h
    have C : |(tipN s.high:ℝ)/denom| ≤ 1.61 := by
      cases s.high <;> norm_num [tipN,denom]
    have K := attenuate d.levels.tip C W.up
      ((abs_of_nonneg (sqrt_nonneg _)).trans_le (W.upCap.trans (by norm_num)))
    have E : exp (-2*t)*χ u (x+t) =
        ep u x * (u.shape.val 1-u.shape.val (x+t)) := by
      rw [χ,← mul_assoc,right_ratio,Law.afterOne_eq,ite_eq_right r.not_gt,mul_zero,sub_zero,ep]
    rw [E,abs_le] at V
    rw [abs_le] at K
    rw [NearPrice.rise,right,ite_eq_left r,abs_le]
    unfold ep at *
    constructor <;> linarith only [V.1,V.2,K.1,K.2]
  have B : b₀ ∈ Icc (0.16:ℝ) 0.17 := by norm_num [b₀]
  rw [NearPrice.rise,(ref_piece u).off _ (fun j ↦ r.not_ge j.2),right,ite_eq_right r.not_ge,
    Shape.val,ite_eq_right a.not_gt,ite_eq_right (by linarith only [r,B.2]),
    ite_eq_right (by linarith only [r,B.1]),ite_eq_right r.le.not_gt,d.late]
  norm_num [ev,Enclose.eval]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.scale_err
#check @NearPrice.Data.fall
#check @NearPrice.Data.rise
#print axioms NearPrice.scale_err
#print axioms NearPrice.Data.fall
#print axioms NearPrice.Data.rise
