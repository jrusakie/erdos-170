module

public import Ruler170.TinySigns

/-! Control lineal de la transformada y de su autocorrelación completa. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

theorem cosine_step {g : ℝ → ℝ} (j : Continuous g) {c : ℝ}
    (b : (∫ t in (0:ℝ)..1, |g t|) ≤ c*π) (x y : ℝ) :
    |cosine g x-cosine g y| ≤ c*|x-y| := by
  have P : (0:ℝ) ≤ 1 := by norm_num
  have K : Continuous (fun t ↦ g t*cos (x*t)) := by fun_prop
  have Q : Continuous (fun t ↦ g t*cos (y*t)) := by fun_prop
  rw [cosine,cosine,← sub_div,abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos,
    ← intervalIntegral.integral_sub (K.intervalIntegrable _ _) (Q.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs P).trans
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right b (abs_nonneg (x-y))).trans_eq (by ring))
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on P
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_cos_sub_cos_le _ _).trans
  rw [← sub_mul,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (abs_nonneg _) ht.2

theorem f_step (x y : ℝ) : |f x-f y| ≤ |x-y| := by
  rw [f,image_zero]
  have C := Q_cont 0
  have B : (∫ t in (0:ℝ)..1, |Q 0 t|) ≤ 1*π := by
    have H : (∫ t in (0:ℝ)..1, |Q 0 t|) ≤ ∫ t in (0:ℝ)..1, (Q 0 t)^2 + 1 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (C.abs.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t _
      have E := sq_nonneg (|Q 0 t|-1)
      rw [sub_sq,sq_abs] at E
      linarith only [E,sq_nonneg (Q 0 t)]
    rw [intervalIntegral.integral_add (f:=fun t ↦ Q 0 t^2) (g:=fun _ ↦ 1) ((C.pow 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at H
    linarith only [q_norm,pi_gt_d2,H]
  exact (cosine_step C B x y).trans_eq (one_mul _)

theorem square_step (x y : ℝ) : |squareQ.image x - squareQ.image y| ≤ 0.122*|x-y| := by
  apply cosine_step (g:=squareQ.profile) squareQ.tab.P_cont
  simp_rw [squareQ_spec,profile_eq,abs_pow,sq_abs]
  linarith only [q_norm,pi_gt_d2]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.f_step
#check @Ruler170.FinitePoly.Tiny.square_step
#print axioms Ruler170.FinitePoly.Tiny.f_step
#print axioms Ruler170.FinitePoly.Tiny.square_step
