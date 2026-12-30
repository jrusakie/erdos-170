module

public import Ruler170.JetError
public import Ruler170.EncloseRanges

/-!
# Correlations, symmetrization and the scalar curvature test
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

open Ruler170.Stationary

theorem h_good : Good forward := by
  refine ⟨forward_ok,by decide,fun x ↦ ?_⟩
  rw [seed_eq]
  exact (h_range x).trans (by norm_num)

theorem v_good : Good dual :=
  ⟨dual_ok,by decide,fun x ↦ (v_height x).trans (by norm_num)⟩

theorem p_good : Good slope :=
  ⟨slope_ok,by decide,fun x ↦ (p_range x).trans (by norm_num)⟩

theorem corr_eq (f g : ℝ → ℝ) (t : ℝ) :
    corr f g t = conv (fun x ↦ f (1-x)) g (1+t) := by
  rw [corr,← integral_sub_left_eq_self (fun x ↦ f x * g (x+t)) volume 1,conv]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by simp only [show 1-x+t = 1+t-x by ring]

theorem symm_eq (t : ℝ) (l : t ≤ 2) :
    symm dual.val seed.val t = conv dual.val seed.val t + corr dual.val seed.val t := by
  have K : Integrable (fun x ↦ dual.val x * seed.val (t-x)) := by
    rw [← seed_eq]
    exact (near v_good false).integrable (near h_good false) l
  have P := v_piece.product h_piece.integrable t
  unfold Stationary.symm
  simp_rw [mul_add,add_comm t]
  exact integral_add K P

theorem form_eq (v p : ℝ → ℝ) :
    form v p = corr v p 0 + conv v (conv p (fun x ↦ p (1-x))) 1 := by
  have H (t : ℝ) : corr p p t = conv p (fun x ↦ p (1-x)) (1-t) := by
    rw [corr,conv]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by simp only [show 1-(1-t-x) = x+t by ring]
  unfold form triple pair
  simp_rw [H]
  simp only [corr,conv,add_zero]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.form_eq
