module

public import Ruler170.TinyDrop

/-! Complemento exacto de la autocorrelación y truncamiento unilateral. -/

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

theorem product_int (z : ℝ) : Integrable (fun x ↦ f x * f (z-x)) := by
  have := f_cont
  apply (squared_f.add (squared_f.comp_sub_left z)).mono'
    (show Continuous (fun x ↦ f x * f (z-x)) by fun_prop).aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  change ‖f x * f (z-x)‖ ≤ f x^2 + f (z-x)^2
  rw [norm_eq_abs,abs_mul]
  have E := sq_nonneg (|f x|-|f (z-x)|)
  rw [sub_sq,sq_abs,sq_abs] at E
  linarith only [E,sq_nonneg (f x),sq_nonneg (f (z-x))]

variable {L z : ℝ}

theorem reflected_tail (L z : ℝ) :
    (∫ x in Iic (z-L), f x*f (z-x)) = ∫ x in Ioi L, f x*f (z-x) := by
  let G := fun x ↦ f x*f (z-x)
  rw [integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self ((Iio (z-L)).indicator G) volume z]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : L < x
  · rw [indicator_of_mem (show z-x ∈ Iio (z-L) from sub_lt_sub_left a z),
      indicator_of_mem (mem_Ioi.mpr a)]
    unfold G
    rw [sub_sub_cancel,mul_comm]
  rw [indicator_of_notMem (show z-x ∉ Iio (z-L) by simp;linarith),
    indicator_of_notMem (show x ∉ Ioi L from a)]

theorem complement_area (v : z ≤ 2*L) :
    squareQ.image z - core L z = 2*(∫ x in Ioi L, f x * f (z-x)) := by
  have I := product_int z
  rw [← f_convolution,core,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith : z-L ≤ L),← intervalIntegral.integral_Iic_sub_Iic I.integrableOn I.integrableOn,
    reflected_tail,← intervalIntegral.integral_Iic_add_Ioi (b:=L) I.integrableOn I.integrableOn]
  ring

theorem shift_tail (g : ℝ → ℝ) (L z : ℝ) :
    (∫ x in Ioi L, g (x-z)) = ∫ x in Ioi (L-z), g x := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Ioi (L-z)).indicator g) z]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : L < x
  · rw [indicator_of_mem (mem_Ioi.mpr a),indicator_of_mem (mem_Ioi.mpr (sub_lt_sub_right a z))]
  rw [indicator_of_notMem (show x ∉ Ioi L from a),
    indicator_of_notMem (show x-z ∉ Ioi (L-z) by simp;linarith)]

theorem core_error (h : 358 ≤ L) (d : z ≤ L-40) :
    squareQ.image z - core L z ≤ 0.015/L^4 := by
  have P : 0 < L := by linarith
  have I : Integrable (fun x ↦ |f (x-z)|) := f_int.abs.comp_sub_right z
  have E (x : ℝ) (a : x ∈ Ioi L) : f x * f (z-x) ≤ 6.4/L^4 * |f (x-z)| := by
    have X : L < x := a
    obtain ⟨A,B⟩ := f_tail (by linarith : 150 ≤ x)
    rw [← f_even (z-x),neg_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) A).trans
      (mul_le_mul_of_nonneg_right (B.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ P.le X.le 4))) (abs_nonneg _))
  have C := setIntegral_mono_on (product_int z).integrableOn (I.integrableOn.const_mul (6.4/L^4))
    measurableSet_Ioi E
  rw [integral_const_mul,shift_tail (fun x ↦ |f x|)] at C
  have D := (integral_mono_measure
    (Measure.restrict_mono (Ioi_subset_Ioi (by linarith : 40 ≤ L-z)) le_rfl)
    (ae_of_all _ fun x ↦ abs_nonneg _) f_int.abs.integrableOn).trans tail_40
  rw [complement_area (by linarith : z ≤ 2*L)]
  exact (mul_le_mul_of_nonneg_left (C.trans (mul_le_mul_of_nonneg_left D (by positivity)))
    (by norm_num : (0:ℝ) ≤ 2)).trans (by field_simp;norm_num)

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.complement_area
#check @Ruler170.FinitePoly.Tiny.core_error
#print axioms Ruler170.FinitePoly.Tiny.complement_area
#print axioms Ruler170.FinitePoly.Tiny.core_error
