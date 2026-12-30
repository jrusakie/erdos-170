module

public import Ruler170.FilterKernelSign
public import Ruler170.FilterTally

/-! Transferencia de los momentos a la recta por paridad del perfil. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration

namespace Panel
variable (p : Panel) (s : p.Sound)
include s

theorem clip_moment (j : ℕ) {g : ℝ → ℝ} (a : Continuous g) (b : g 0 = 0) :
    (∫ x, g (p.clip x) * |x|^j) = 2*∫ x in (0:ℝ)..1, g (p.P x)*x^j := by
  let f := fun x ↦ g (p.P x) * |x|^j
  have E : Continuous f := (a.comp p.P_cont).mul (continuous_id'.abs.pow j)
  have I : (∫ x, g (p.clip x) * |x|^j) = ∫ x in (-1:ℝ)..1, f x := by
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ Icc (-1:ℝ) 1
    · rw [p.clip_eq h,indicator_of_mem h]
    rw [p.clip_zero h,b,zero_mul,indicator_of_notMem h]
  have F : (∫ x in (-1:ℝ)..0, f x) = ∫ x in (0:ℝ)..1, f x := by
    have H := intervalIntegral.integral_comp_neg f (a:=0) (b:=1)
    rw [neg_zero] at H
    rw [← H]
    simp only [f,s.even,abs_neg]
  rw [I,← intervalIntegral.integral_add_adjacent_intervals
    (E.intervalIntegrable (-1) 0) (E.intervalIntegrable 0 1),F,← two_mul]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro y hy
  simp only [f,abs_of_nonneg hy.1]

theorem signed :
    mass p.clip = p.ordinary 0 ∧ two p.clip = p.ordinary 2 ∧ four p.clip = p.ordinary 4 := by
  have J (j : ℕ) := p.clip_moment s j (g:=fun t ↦ t) continuous_id rfl
  exact ⟨by simpa [mass,ordinary] using J 0,
    by simpa [two,ordinary] using J 2,
    by simpa [four,ordinary,Even.pow_abs (show Even 4 by decide)] using J 4⟩

theorem abs_prices :
    size p.clip = p.modulus 0 ∧ firstAbs p.clip = p.modulus 1 ∧ secondAbs p.clip = p.modulus 2 := by
  have E (j : ℕ) : (∫ x, |p.clip x| * |x|^j) = p.modulus j := by
    rw [p.clip_moment s j continuous_id'.abs abs_zero,modulus]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x h
    simp only [abs_mul,abs_of_nonneg (pow_nonneg h.1 j)]
  exact ⟨by simpa [size] using E 0,by simpa [firstAbs] using E 1,
    by simpa [secondAbs] using E 2⟩

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.signed
#check @Ruler170.FinitePoly.Panel.abs_prices
#print axioms Ruler170.FinitePoly.Panel.signed
#print axioms Ruler170.FinitePoly.Panel.abs_prices
