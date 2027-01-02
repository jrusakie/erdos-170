module

public import Ruler170.JointLineEnergy
public import Ruler170.JetBudget

/-! Norma de las tres partes regulares con la normalización del núcleo conjunto. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


def factor := 1/(2*(0.6219:ℝ))
theorem factor_pos : 0 < factor := by norm_num [factor]

theorem pair_at : Pair.val b₀ ≤ 0.7262 :=
  (Schur.decay_anti (show 0.16 ≤ b₀ by norm_num [b₀])).trans Schur.threshold_upper.le

theorem ray_top (x : ℝ) : Pair.ray x ≤ 0.7262 := by
  rcases le_or_gt x b₀ with h|h
  · rw [Pair.left h]
    norm_num
  rw [Pair.right h]
  exact (Schur.decay_anti h.le).trans pair_at

theorem slope_hs : Pair.slope.hs ≤ 0.7262^2 := by
  apply Pair.hs_by_rows _ (sq_nonneg _)
  intro x _
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_const ((0.7262:ℝ)^2)) (ae_of_all _ fun y ↦ ?_)) ?_
  · have d : |Pair.ray (y-x)-Pair.ray (x-y)| ≤ 0.7262 := by
      exact abs_le.mpr ⟨by linarith only [(Pair.ray_bounds (y-x)).1,ray_top (x-y)],
        by linarith only [(Pair.ray_bounds (x-y)).1,ray_top (y-x)]⟩
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) d 2)
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) Pair.length_mesh

theorem pair_hs : factor^2 * Pair.slope.hs ≤ 0.59^2 :=
  (mul_le_mul_of_nonneg_left slope_hs (sq_nonneg factor)).trans (by norm_num [factor])

theorem pair_price : factor * Pair.val b₀ ≤ 0.586 :=
  (mul_le_mul_of_nonneg_left pair_at factor_pos.le).trans (by norm_num [factor])

def regular (U V : Array2) := (U.add V).add (Pair.slope.scale factor)

theorem regular_hs {U V : Array2} {l r : ℝ} (p : 0 < l) (q : 0 < r)
    (d : U.hs ≤ l^2) (e : V.hs ≤ r^2) : (regular U V).hs ≤ (l+r+0.59)^2 := by
  have E : (U.add V).hs ≤ (l+r)^2 :=
    Array2.hs_combine (V := V) (t := 1) p q d (by simpa only [one_pow,one_mul] using e)
      (ae_of_all _ (fun z ↦ by simp only [Array2.add,one_mul]))
  exact Array2.hs_combine (add_pos p q) (by norm_num) E pair_hs (ae_of_all _ (fun _ ↦ rfl))

theorem regular_top : (regular top_phi.lag top_eta.anti).hs ≤ 9.88^2 := by
  exact (regular_hs (by norm_num) (by norm_num) lag_top_hs anti_top_hs).trans (by norm_num)

theorem regular_bottom : (regular bottom_phi.lag bottom_eta.anti).hs ≤ 10.86^2 := by
  exact (regular_hs (by norm_num) (by norm_num) lag_bottom_hs anti_bottom_hs).trans (by norm_num)

theorem fits_joint {K : Kernel} {q : Jet K} {d : ℝ} (p : 0 ≤ d)
    (h : q.regular.hs ≤ d^2) (e : d+q.height ≤ 17.89) : q.Fits 0.00382 := by
  refine ⟨d,p,h,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  apply (mul_le_mul_of_nonneg_left e dx_pos.le).trans
  calc
    dx*17.89 ≤ 0.00382 * 3.141592 := by norm_num [dx,b₀]
    _ ≤ 0.00382 * π := mul_le_mul_of_nonneg_left pi_gt_d6.le (by norm_num)

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @regular_top
#check @regular_bottom
#check @pair_price
#check @fits_joint
#print axioms regular_top
#print axioms regular_bottom
#print axioms pair_price
#print axioms fits_joint
