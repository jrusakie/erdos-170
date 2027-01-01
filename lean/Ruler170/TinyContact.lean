module

public import Ruler170.TinySlope

/-! Contacto lineal del núcleo incluso en el corte, sin ninguna hipótesis adicional sobre la ley. -/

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

variable {L z : ℝ} (h : 358 ≤ L)
include h

theorem small_tail : (∫ x in Ioi L, |f x|) ≤ 0.001 := by
  apply (mass_tail (by linarith : 150 ≤ L)).trans
  rw [div_le_iff₀ (pow_pos (by linarith : 0 < L) 3)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 3]

theorem cut_step (u : 0 ≤ z) (v : z ≤ 2*L) :
    core L 0-core L z ≤ 0.124*z := by
  have E (x : ℝ) : f x * f (z-x) - f x * f (0-x) ≤ |f x| * z := by
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((f_step _ _).trans_eq (by
      rw [show z-x-(0-x) = z by ring,abs_of_nonneg u])) (abs_nonneg _)
  have S := integral_mono (μ:=volume.restrict (Ioi L))
    ((product_int z).sub (product_int 0)).integrableOn (f_int.abs.mul_const z).integrableOn E
  change (∫ x in Ioi L, f x*f (z-x) - f x*f (0-x)) ≤ ∫ x in Ioi L, |f x| * z at S
  rw [integral_sub (product_int z).integrableOn (product_int 0).integrableOn,integral_mul_const] at S
  have V := S.trans (mul_le_mul_of_nonneg_right (small_tail h) u)
  have K := (le_abs_self _).trans (square_step 0 z)
  rw [zero_sub,abs_neg,abs_of_nonneg u] at K
  linarith only [complement_area (by linarith : 0 ≤ 2*L),complement_area v,V,K]

theorem level_cap : level L ^ 2 ≤ 0.001 := by
  apply le_of_mul_le_mul_right _ (pow_pos (by linarith : 0 < L) 4)
  rw [level_sq (by linarith)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 4]

theorem raw_contact : LocalContact (raw L) L 0 0.125 := by
  intro z i
  rw [area_core le_rfl (by linarith : 0 ≤ 2*L),area_core i.1 i.2,fund,fund]
  linarith only [cut_step h i.1 i.2,mul_le_mul_of_nonneg_right (level_cap h) i.1]

theorem raw_height : kernel (raw L) 0 0 ≤ 0.13 := by
  have P : 0 < L := by linarith
  have E : core L 0 ≤ 0.122 := by
    simp only [core,zero_sub,f_even,← sq]
    exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x ↦ sq_nonneg _)
      squared_f).trans (f_energy.bill (by norm_num) (by norm_num))
  have V : fund L 0 ≤ 0.008 := by
    rw [fund,level,sub_zero,div_pow]
    have K := pow_le_pow_left₀ (floor_range h).1.le (floor_range h).2 2
    field_simp
    linarith only [K,h]
  rw [area_core le_rfl (by linarith : 0 ≤ 2*L)]
  linarith only [E,V]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.cut_step
#check @Ruler170.FinitePoly.Tiny.raw_contact
#check @Ruler170.FinitePoly.Tiny.raw_height
#print axioms Ruler170.FinitePoly.Tiny.cut_step
#print axioms Ruler170.FinitePoly.Tiny.raw_contact
#print axioms Ruler170.FinitePoly.Tiny.raw_height
