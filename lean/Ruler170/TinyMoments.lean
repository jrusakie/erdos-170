module

public import Ruler170.TinyArea

/-! Momentos de los factores con corte recto antes de normalizar. -/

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

variable {L : ℝ} (h : 358 ≤ L)
include h

theorem slice_four : four (slice L f) ≤ 1.1*L^2 := by
  have P : 0 < L := by linarith
  have F : IntegrableOn (fun x ↦ (x^3*f x)*x) (Icc (-L) L) :=
    (((continuous_id'.pow 3).mul f_cont).mul continuous_id').integrableOn_Icc
  have S := Forms.schwarz_integral (f:=fun x ↦ x^3*f x) (g:=fun x ↦ x)
    six_energy.1.integrableOn ((continuous_id'.pow 2).integrableOn_Icc) F
  have B : (∫ x in Icc (-L) L, x^2) = 2*L^3/3 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self P.le),integral_pow]
    norm_num
    ring
  have U := (integral_mono_measure (Measure.restrict_le_self (s:=Icc (-L) L))
    (ae_of_all _ fun _ ↦ sq_nonneg _) six_energy.1).trans six_cap
  rw [four,slice_product]
  simp_rw [show ∀ x : ℝ, x^3*f x*x = f x*x^4 from fun x ↦ by ring,B] at S
  apply le_of_sq_le_sq _ (by positivity)
  refine S.trans ((mul_le_mul_of_nonneg_right U (by positivity)).trans ?_)
  linarith only [pow_pos P 3,mul_le_mul_of_nonneg_right h (pow_pos P 3).le]

theorem flat_two : two (flatPart L) = floorMass L * L^2/3 := by
  have P : 0 < L := by linarith
  rw [two,flatPart,slice_product,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self P.le),integral_pow,level]
  norm_num
  field_simp
  ring

theorem flat_four : four (flatPart L) = floorMass L * L^4/5 := by
  have P : 0 < L := by linarith
  rw [four,flatPart,slice_product,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self P.le),integral_pow,level]
  norm_num
  field_simp
  ring

theorem raw_spread : dispersion (raw L) ≤ 12.2*0.95 := by
  have P : 0 < L := by linarith
  have S := mul_le_mul (slice_mass h).2 (slice_two h).2 (slice_two h).1 (by norm_num)
  simp only [dispersion,Fin.sum_univ_two,raw,ite_true,one_ne_zero,ite_false,
    flat_mass h,flat_two h]
  linarith only [S,floor_sq P]

theorem raw_fourth : fourth (raw L) ≤ 2.3*L^2 := by
  have P : 0 < L := by linarith
  have S := mul_le_mul_of_nonneg_left (slice_four h) (slice_positive h)
  have V := mul_le_mul_of_nonneg_right (slice_mass h).2 (show 0 ≤ 1.1*L^2 by positivity)
  have T := pow_le_pow_left₀ (slice_two h).1 (slice_two h).2 2
  simp only [fourth,Fin.sum_univ_two,raw,ite_true,one_ne_zero,ite_false,
    flat_mass h,flat_two h,flat_four h]
  linarith only [S,V,T,congrArg (fun y ↦ y*L^2) (floor_sq P),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 2]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.slice_four
#check @Ruler170.FinitePoly.Tiny.raw_spread
#check @Ruler170.FinitePoly.Tiny.raw_fourth
#print axioms Ruler170.FinitePoly.Tiny.slice_four
#print axioms Ruler170.FinitePoly.Tiny.raw_spread
#print axioms Ruler170.FinitePoly.Tiny.raw_fourth
