module

public import Ruler170.TinyFirst

/-! Cancelación de la fase en el factor uniforme y coste de su inclinación. -/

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

variable {L t : ℝ}

theorem phase_area (p : 0 < L) (u : 1 < t) :
    ‖∫ x in Icc (-L) L, phase t x‖ ≤ 2 := by
  have P : 0 < t := by linarith
  have C : Continuous (phase t) := by unfold phase;fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self p.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ primitive_D P x)
      (C.intervalIntegrable _ _),← mul_sub,norm_mul,handle,norm_div,Complex.norm_I,
    Complex.norm_real,norm_eq_abs,abs_of_pos P]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [phase_norm,phase_norm]
  field_simp
  linarith

variable (h : 358 ≤ L)
include h

theorem plain_wave (u : 1 < t) : ‖Filtration.wave (flatPart L) t‖ ≤ 2*level L := by
  have E : Filtration.wave (flatPart L) t =
      (∫ x in Icc (-L) L, phase t x)*(level L:ℂ) := by
    rw [Filtration.wave,← integral_mul_const,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases i : x ∈ Icc (-L) L
    · rw [flatPart,slice_in i,indicator_of_mem i]
    rw [flatPart,slice_out i,indicator_of_notMem i,Complex.ofReal_zero,mul_zero]
  rw [E,norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (level_pos h)]
  exact mul_le_mul_of_nonneg_right (phase_area (by linarith) u) (level_pos h).le

theorem flat_point (x : ℝ) :
    |tilted (rate L) (flatPart L) x - flatPart L x| ≤ 0.12*|flatPart L x| := by
  rw [tilted,← sub_one_mul,abs_mul]
  by_cases a : x ∈ Icc (-L) L
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have E := on_cut (by linarith : 0 < L) a
    have H := pow_le_pow_left₀ (abs_nonneg _) E 2
    rw [sq_abs] at H
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (exp_error E),abs_le.mp E,H]
  rw [flatPart,slice_out a,abs_zero,mul_zero,mul_zero]

theorem flat_wave (u : 1 < t) :
    ‖Filtration.wave (tilted (rate L) (flatPart L)) t‖ ≤ 0.028/L := by
  have P : 0 < L := by linarith
  have J : Integrable (flatPart L) := (Shares.restricted continuous_const).first
  have H := wave_gap (tilted_int continuous_const (rate L) L) J
    (J.abs.const_mul 0.12) (flat_point h) t
  rw [integral_const_mul] at H
  simp_rw [flat_abs h] at H
  change _ ≤ 0.12*mass (flatPart L) at H
  rw [flat_mass h] at H
  apply (norm_le_norm_sub_add _ (Filtration.wave (flatPart L) t)).trans
  refine (add_le_add H (plain_wave h u)).trans ?_
  unfold level floorMass
  have T : √(0.05:ℝ) ≤ 0.225 := by rw [Real.sqrt_le_iff];norm_num
  field_simp
  linarith only [T,h,mul_le_mul_of_nonneg_right T P.le]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.phase_area
#check @Ruler170.FinitePoly.Tiny.plain_wave
#check @Ruler170.FinitePoly.Tiny.flat_wave
#print axioms Ruler170.FinitePoly.Tiny.phase_area
#print axioms Ruler170.FinitePoly.Tiny.plain_wave
#print axioms Ruler170.FinitePoly.Tiny.flat_wave
