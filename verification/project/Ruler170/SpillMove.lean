module

public import Ruler170.SpillLeftCap

/-! Cambios de variable de los dos sumandos trasladados de fourth. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

theorem flux_flat {f : Test} {a b k : ℝ} (l : a ≤ b) (e : ∀ x ∈ Icc a b, f.val x = 0) :
    flux f k a = flux f k b := by
  refine (sub_eq_zero.mp ?_).symm
  rw [flux_sub]
  have z : (∫ x in a..b, (f.val x)^2 * exp (k*x)) = ∫ _ in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le l]
    intro x h
    simp [e x h]
  rw [z]
  simp

theorem shape_end (u : Front) {y : ℝ} (h : 1 ≤ y) :
    flux u.shape 4 y = flux u.shape 4 1 := by
  rw [← sub_eq_zero,flux_sub,intervalIntegral.integral_of_le h]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp [(ref_piece u).off x (fun H ↦ hx.1.not_ge H.2)]

theorem plus_move (u : Front) {t : ℝ} (h : 0 ≤ t) :
    (∫ x in (0.05:ℝ)..1.11, ((shift (-t) u.shape).val x)^2 * exp (4*x)) ≤
      exp (-4*t)*flux u.shape 4 1 := by
  have E := intervalIntegral.integral_comp_add_right
    (fun z ↦ u.shape.val z ^ 2 * exp (4*z)) (a := 0.05) (b := 1.11) t
  rw [← flux_sub,shape_end u (by linarith only [h])] at E
  have P := flux_mono u.shape 4 (show 0 ≤ 0.05+t by linarith only [h])
  rw [flux_zero] at P
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_self _ P) (exp_pos (-4*t)).le)
  rw [← E,← intervalIntegral.integral_const_mul]
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro x _
  change (u.shape.val (x- -t))^2 * exp (4*x) =
    exp (-4*t)*((u.shape.val (x+t))^2 * exp (4*(x+t)))
  rw [sub_neg_eq_add,show 4*x = -4*t+4*(x+t) by ring,exp_add]
  ring

theorem minus_move (u : Front) (b : 0.16 ≤ u.b) {t : ℝ} (h : t ≤ 1) :
    (∫ x in (0.05:ℝ)..1.11, ((mirrorAt t u.shape).val x)^2 * exp (4*x)) =
      exp (4*t)*flux u.shape (-4) (t-0.05) := by
  have E := intervalIntegral.integral_comp_sub_left
    (fun z ↦ u.shape.val z ^ 2 * exp (-4*z)) (a := 0.05) (b := 1.11) t
  have F : flux u.shape (-4) (t-1.11) = flux u.shape (-4) 0 :=
    flux_flat (by linarith only [h])
      (fun x hx ↦ (ref_piece u).off x (fun j ↦ by linarith only [j.1,hx.2,b]))
  rw [← flux_sub,F,flux_zero,sub_zero] at E
  rw [← E,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [mirrorAt_apply,show 4*x = 4*t + -4*(t-x) by ring,exp_add]
  ring

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.shape_end
#check @Wide.plus_move
#check @Wide.minus_move
#print axioms Wide.shape_end
#print axioms Wide.plus_move
#print axioms Wide.minus_move
