module

public import Ruler170.TinyExcess

/-! Dos momentos absolutos desde la energía ponderada de grado seis. -/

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

theorem first_int : Integrable (fun x ↦ |f x| * |x|) := by
  simpa only [abs_mul,mul_comm] using xf_int.abs

theorem second_int : Integrable (fun x ↦ |f x| * x^2) := by
  simpa only [abs_mul,abs_pow,sq_abs,mul_comm] using xxf_int.abs

theorem second_cap : (∫ x, |f x| * x^2) ≤ 30 := by
  let G := fun x : ℝ ↦ |x|/(40+x^2)
  have V (x : ℝ) : G x ^ 2 ≤ rho 6 x := by
    unfold G rho
    rw [div_pow,sq_abs,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg x]
  have C : Integrable (fun x ↦ G x ^ 2) := by
    apply (rho_int (by norm_num : (0:ℝ) < 6)).mono'
    · exact (show Measurable (fun x ↦ G x ^ 2) by unfold G;fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact V _
  have E (x : ℝ) : |highWeight x| * G x = |f x| * x^2 := by
    unfold highWeight G
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<40+x^2 by positivity)]
    field_simp
    rw [sq_abs]
  have A : Integrable (fun x ↦ |highWeight x|^2) := by simpa only [sq_abs] using high_energy.1
  have B : Integrable (fun x ↦ |highWeight x| * G x) := by simp_rw [E];exact second_int
  have S := Forms.schwarz_integral (f:=fun x ↦ |highWeight x|) (g:=G) A C B
  simp_rw [E,sq_abs] at S
  apply le_of_sq_le_sq _ (by norm_num)
  refine S.trans ((mul_le_mul_of_nonneg_left (integral_mono C (rho_int (by norm_num : (0:ℝ)<6)) V)
    (integral_nonneg (fun _ ↦ sq_nonneg _))).trans ?_)
  rw [rho_area (by norm_num : (0:ℝ)<6),← mul_div_assoc,mul_comm _ π,div_le_iff₀ (by norm_num)]
  exact high_energy.2.trans (by norm_num)

theorem first_cap : (∫ x, |f x| * |x|) ≤ 6 := by
  have V (x : ℝ) : 8*(|f x| * |x|) ≤ |f x| * x^2 + 16*|f x| := by
    have H := sq_nonneg (|x|-4)
    rw [sub_sq,sq_abs] at H
    linarith only [mul_le_mul_of_nonneg_left H (abs_nonneg (f x))]
  have P := integral_mono (first_int.const_mul 8) (second_int.add (f_int.abs.const_mul 16) : Integrable (fun x ↦ |f x| * x^2 + 16 * |f x|)) V
  rw [integral_add second_int (f_int.abs.const_mul 16),integral_const_mul,integral_const_mul] at P
  linarith only [P,f_size,second_cap]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.second_cap
#check @Ruler170.FinitePoly.Tiny.first_cap
#print axioms Ruler170.FinitePoly.Tiny.second_cap
#print axioms Ruler170.FinitePoly.Tiny.first_cap
