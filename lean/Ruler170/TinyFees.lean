module

public import Ruler170.TinyMoments

/-! Datos absolutos de ambos factores a escala 0,055/L. -/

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

variable {L : ℝ}

theorem slice_abs (g : ℝ → ℝ) (x : ℝ) : |slice L g x| = slice L (fun t ↦ |g t|) x := by
  by_cases a : x ∈ Icc (-L) L
  · rw [slice_in a,slice_in a]
  rw [slice_out a,slice_out a,abs_zero]

theorem slice_size : size (slice L f) ≤ 1.086 := by
  simp_rw [Filtration.size,slice_abs,slice_area]
  exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun x ↦ abs_nonneg _))
    f_int.abs).trans f_size

theorem slice_first : firstAbs (slice L f) ≤ 6 := by
  simp_rw [firstAbs,slice_abs,slice_product]
  exact (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))) first_int).trans first_cap

theorem slice_second : secondAbs (slice L f) ≤ 30 := by
  simp_rw [secondAbs,slice_abs,slice_product]
  exact (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))) second_int).trans second_cap

variable (h : 358 ≤ L)
include h

theorem level_pos : 0 < level L := by
  have P : 0 < L := by linarith
  exact div_pos (floor_range h).1 (by positivity)

theorem flat_abs (x : ℝ) : |flatPart L x| = flatPart L x := by
  simp only [flatPart,slice_abs,abs_of_pos (level_pos h)]

theorem flat_size : size (flatPart L) ≤ 0.001 := by
  simp_rw [Filtration.size,flat_abs h]
  exact (flat_mass h).trans_le (floor_range h).2

theorem flat_first : firstAbs (flatPart L) ≤ floorMass L * L := by
  simp_rw [firstAbs,flat_abs h,flatPart,slice_product]
  have V (x : ℝ) (hx : x ∈ Icc (-L) L) : level L * |x| ≤ level L * L :=
    mul_le_mul_of_nonneg_left (abs_le.mpr hx) (level_pos h).le
  refine (setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
    (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc V).trans_eq ?_
  rw [← flat_mass h,mass,flatPart,slice_area,integral_mul_const]

theorem flat_second : secondAbs (flatPart L) = floorMass L * L^2/3 := by
  simp_rw [secondAbs,flat_abs h]
  exact flat_two h

theorem fee_bounds (i : Fin 2) :
    size (raw L i) ≤ (if i = 0 then 1.086 else 0.001) ∧
    (0.055/L)*firstAbs (raw L i) ≤ 0.001 ∧ (0.055/L)^2*secondAbs (raw L i) ≤ 0.00001 := by
  have P : 0 < L := by linarith
  unfold raw
  split
  · refine ⟨slice_size, (mul_le_mul_of_nonneg_left slice_first (by positivity)).trans ?_,
      (mul_le_mul_of_nonneg_left slice_second (by positivity)).trans ?_⟩
    · field_simp
      linarith
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 2]
  refine ⟨flat_size h,(mul_le_mul_of_nonneg_left (flat_first h) (by positivity)).trans ?_,?_⟩
  · rw [show 0.055/L*(floorMass L*L) = 0.055*floorMass L by field_simp]
    linarith only [(floor_range h).2]
  rw [flat_second h,show (0.055/L)^2*(floorMass L*L^2/3) = 0.055^2*floorMass L/3 by field_simp]
  linarith only [(floor_range h).2]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.fee_bounds
#print axioms Ruler170.FinitePoly.Tiny.fee_bounds
