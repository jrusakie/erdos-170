module

public import Ruler170.TinyBell

/-! Control del exceso absoluto mediante el peso 225/16+x². -/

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

def rho (r x : ℝ) := (r^2+x^2)⁻¹

variable {r : ℝ} (h : 0 < r)
include h

theorem rho_eq (x : ℝ) : rho r x = bell (x/r) / r^2 := by
  unfold rho bell
  field_simp

theorem rho_int : Integrable (rho r) := by
  simp_rw [show rho r = fun x ↦ bell (x/r) / r^2 from funext (rho_eq h)]
  exact (integrable_inv_one_add_sq.comp_div h.ne').div_const _

theorem rho_sq : Integrable (fun x ↦ rho r x ^ 2) := by
  simp_rw [rho_eq h,div_pow]
  exact (bell_int.comp_div h.ne').div_const _

theorem rho_area : (∫ x, rho r x) = π/r := by
  rw [change_scale h (rho r)]
  simp_rw [rho_eq h, mul_div_cancel_left₀ _ h.ne',integral_div]
  unfold bell
  rw [integral_univ_inv_one_add_sq]
  field_simp

theorem rho_square : (∫ x, rho r x ^ 2) = π/(2*r^3) := by
  rw [change_scale h (fun x ↦ rho r x ^ 2)]
  simp_rw [rho_eq h,mul_div_cancel_left₀ _ h.ne',div_pow,integral_div,bell_area]
  field_simp

omit h

theorem f_size : (∫ x, |f x|) ≤ 1.086 := by
  have E (x : ℝ) : |lowWeight x| * rho (15/4) x = |f x| := by
    rw [lowWeight,abs_mul,abs_of_pos (show (0:ℝ) < 225/16+x^2 by positivity),
      rho,show ((15:ℝ)/4)^2 = 225/16 by norm_num]
    field_simp
  have A : Integrable (fun x ↦ |lowWeight x|^2) := by simpa only [sq_abs] using low_energy.1
  have B : Integrable (fun x ↦ |lowWeight x| * rho (15/4) x) := by simp_rw [E];exact f_int.abs
  have S := Forms.schwarz_integral (f:=fun x ↦ |lowWeight x|) (g:=rho (15/4))
    A (rho_sq (by norm_num)) B
  simp_rw [E,sq_abs,rho_square (by norm_num : (0:ℝ) < 15/4)] at S
  apply le_of_sq_le_sq _ (by norm_num)
  refine S.trans ?_
  rw [← mul_div_assoc,mul_comm _ π,div_le_iff₀ (by norm_num)]
  exact low_energy.2.trans (by norm_num)

theorem f_excess : (∫ x, |f x| - f x) ≤ 0.086 := by
  rw [integral_sub f_int.abs f_int,f_mass]
  linarith only [f_size]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.rho_square
#check @Ruler170.FinitePoly.Tiny.f_size
#check @Ruler170.FinitePoly.Tiny.f_excess
#print axioms Ruler170.FinitePoly.Tiny.rho_square
#print axioms Ruler170.FinitePoly.Tiny.f_size
#print axioms Ruler170.FinitePoly.Tiny.f_excess
