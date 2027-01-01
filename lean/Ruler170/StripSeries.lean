module

public import Ruler170.StripGrid

/-! Integración término a término en la coordenada normalizada x/Z. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def polyTone (p : Panel) (j k n : ℕ) (x : ℝ) :=
  2*∫ t in (0:ℝ)..1, p.P t*t^k * partialSum j n (x*t)

theorem series_eq (p : Panel) (j k n Z : ℕ) (y : ℝ) :
    polyTone p j k n (Z*y) = y^j * seriesAt p Z j k 0 n (y^2) := by
  have C := p.P_cont
  simp only [polyTone,partialSum,term,Finset.mul_sum,seriesAt,Nat.zero_add]
  rw [intervalIntegral.integral_finsetSum (f:=fun i t ↦
    p.P t*t^k*((-1:ℝ)^i*((Z*y*t)^(2*i+j)/((2*i+j).factorial:ℝ))))
    (fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lead,Panel.ordinary]
  simp only [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [pow_add,pow_mul,mul_pow]
  ring

theorem poly_error (p : Panel) {j n : ℕ} (a : j ≤ 1) (k : ℕ) {x : ℝ}
    (l : 0 ≤ x) (h : x ≤ 2*n+1) :
    |tone p j k x-polyTone p j k n x| ≤ p.modulus 0 * term j x n := by
  have C := p.P_cont
  have T : Continuous (fun t ↦ trig j (x*t)) := by
    unfold trig
    split <;> fun_prop
  have S : Continuous (fun t ↦ partialSum j n (x*t)) := by
    unfold partialSum term
    fun_prop
  have I : Continuous (fun t ↦ p.P t*t^k) := by fun_prop
  rw [tone,polyTone,← mul_sub,← intervalIntegral.integral_sub
    (f:=fun t ↦ p.P t*t^k * trig j (x*t)) (g:=fun t ↦ p.P t*t^k * partialSum j n (x*t))
    ((I.mul T).intervalIntegrable _ _) ((I.mul S).intervalIntegrable _ _),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),Panel.modulus,mul_assoc,
    ← intervalIntegral.integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ← norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t u
  have o := u.1.le
  have e := mul_le_of_le_one_right l u.2
  have d := error a (mul_nonneg l o) (e.trans h)
  have f : term j (x*t) n ≤ term j x n :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg l o) e _) (by positivity)
  rw [norm_eq_abs,← mul_sub,abs_mul,abs_mul,pow_zero,mul_one,abs_of_nonneg (pow_nonneg o k)]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ o u.2))
    (d.trans f) (abs_nonneg _) (abs_nonneg _)

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.series_eq
#check @Ruler170.FinitePoly.Strip.poly_error
#print axioms Ruler170.FinitePoly.Strip.series_eq
#print axioms Ruler170.FinitePoly.Strip.poly_error
