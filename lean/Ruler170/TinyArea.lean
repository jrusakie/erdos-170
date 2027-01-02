module

public import Ruler170.TinyCut

/-! Compensación de la masa y segundo momento del primer factor. -/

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

theorem slice_mass :
    1-4.28/L^3 ≤ mass (slice L f) ∧ mass (slice L f) ≤ 1 := by
  rw [mass,slice_area,even_area (by linarith) f_int f_even,f_mass]
  have E : (∫ x in Ioi L, f x) = ∫ x in Ioi L, |f x| :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      (abs_of_nonneg (f_tail (show 150 ≤ x from le_trans (by linarith : 150 ≤ L)
        (mem_Ioi.mp hx).le)).1).symm
  rw [E]
  constructor
  · have K := mass_tail (by linarith : 150 ≤ L)
    rw [show (4.28:ℝ)/L^3 = 2*(2.14/L^3) by ring]
    linarith only [K]
  exact sub_le_self _ (mul_nonneg (by norm_num) (integral_nonneg (fun _ ↦ abs_nonneg _)))

theorem slice_positive : 0 ≤ mass (slice L f) := by
  apply le_trans _ (slice_mass h).1
  rw [sub_nonneg,div_le_iff₀ (pow_pos (by linarith : 0 < L) 3)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 3]

theorem slice_two :
    0 ≤ two (slice L f) ∧ two (slice L f) ≤ 5.775 := by
  have P : 0 < L := by linarith
  rw [two,slice_product]
  simp_rw [mul_comm (f _) (_^2)]
  rw [even_area P.le xxf_int (fun x ↦ by rw [neg_sq,f_even]),f_two]
  have E : (∫ x in Ioi L, x^2*f x) = ∫ x in Ioi L, |f x| * x^2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have X : L < x := hx
    rw [abs_of_nonneg (f_tail (by linarith : 150 ≤ x)).1,mul_comm]
  rw [E]
  constructor
  · have V := second_tail (by linarith : 150 ≤ L)
    linarith only [V,show 6.4/L ≤ 1 by rw [div_le_iff₀ P];linarith]
  exact sub_le_self _ (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦
    mul_nonneg (abs_nonneg _) (sq_nonneg _)))

theorem flat_mass : mass (flatPart L) = floorMass L := by
  have P : 0 < L := by linarith
  rw [mass,flatPart,slice_area, setIntegral_const,Real.volume_real_Icc_of_le
    (neg_le_self P.le),smul_eq_mul,level]
  field_simp
  ring

theorem raw_sum : squareMass (raw L) = mass (slice L f)^2 + floorMass L^2 := by
  rw [← flat_mass h]
  simp [squareMass,Fin.sum_univ_two,raw,mass]

theorem raw_enough : 1 ≤ squareMass (raw L) := by
  have P : 0 < L := by linarith
  have K : 2*(4.28/L^3) ≤ floorMass L^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos P 2)
    rw [floor_sq P]
    field_simp
    linarith
  rw [raw_sum h]
  linarith only [K,(slice_mass h).1,sq_nonneg (mass (slice L f)-1)]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.slice_mass
#check @Ruler170.FinitePoly.Tiny.slice_two
#check @Ruler170.FinitePoly.Tiny.flat_mass
#check @Ruler170.FinitePoly.Tiny.raw_enough
#print axioms Ruler170.FinitePoly.Tiny.slice_mass
#print axioms Ruler170.FinitePoly.Tiny.slice_two
#print axioms Ruler170.FinitePoly.Tiny.flat_mass
#print axioms Ruler170.FinitePoly.Tiny.raw_enough
