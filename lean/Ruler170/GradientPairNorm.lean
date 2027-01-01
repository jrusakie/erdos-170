module

public import Ruler170.GradientPair

/-!
# A closed estimate for the discarded part of the pair operator

Its two moving boundary terms have total norm at most one. A
uniform bound of one suffices for the ordinary derivative.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Pair
open Ruler170.Stationary (b₀)

theorem length_mesh : volume.real mesh ≤ 1 := by
  rw [mesh,Real.volume_real_Icc,add_sub_cancel_left]
  exact max_le narrow zero_le_one

theorem hs_by_rows (A : Array2) {c : ℝ} (p : 0 ≤ c)
    (e : ∀ x ∈ mesh, (∫ y in mesh, A.val x y ^ 2) ≤ c) : A.hs ≤ c := by
  have E := A.hs_int
  unfold IntegrableOn plane box at E
  rw [← Measure.prod_restrict] at E
  rw [Array2.hs,plane,box,← Measure.prod_restrict,integral_prod _ E]
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  apply le_trans (setIntegral_mono_on E.integral_prod_left (integrable_const c)
    measurableSet_Icc (fun x hx ↦ e x hx))
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left p length_mesh

theorem hs : slope.hs ≤ 1 := by
  apply hs_by_rows _ zero_le_one
  intro x _
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_const (1:ℝ)) (ae_of_all _ fun y ↦ ?_)) ?_
  · change (ray (y-x) - ray (x-y))^2 ≤ 1
    have d : |ray (y-x)-ray (x-y)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [(ray_bounds (y-x)).1,(ray_bounds (y-x)).2,
        (ray_bounds (x-y)).1,(ray_bounds (x-y)).2]
    simpa using pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact length_mesh

theorem cost : jet.height ≤ 1 := by
  have e : 0 ≤ val b₀/2 := div_nonneg (exp_pos _).le (by norm_num)
  change (∑ i : Fin 2, (![minusLine,plusLine] i).cap) ≤ _
  rw [Fin.sum_univ_two]
  change |-(val b₀/2)| + |val b₀/2| ≤ _
  rw [abs_neg,abs_of_nonneg e]
  linarith only [size pos.le]

theorem omitted : (pairKernel b₀).operator.Bound 0.00043 := by
  apply jet.omitted
  refine ⟨1,zero_le_one,(by rw [one_pow]; exact hs),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right cost 1)
    (div_nonneg dx_pos.le pi_pos.le))
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  norm_num [dx,b₀]
  linarith only [Real.pi_gt_d2]

end Pair
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Pair.omitted
