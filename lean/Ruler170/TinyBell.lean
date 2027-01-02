module

public import Ruler170.TinyWeighted

/-! Masa del peso recíproco cuadrático por una primitiva racional. -/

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

def bell (x : ℝ) := (1+x^2)⁻¹

theorem bell_int : Integrable (fun x ↦ bell x ^ 2) := by
  refine integrable_inv_one_add_sq.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (show Measurable (fun x ↦ bell x ^ 2) by unfold bell; fun_prop).aestronglyMeasurable
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),bell,pow_two]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith only [sq_nonneg x]))

theorem bell_limit {l : Filter ℝ} (h : Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ x/(1+x^2)) l (𝓝 0) := by
  have E : (fun x : ℝ ↦ x/(1+x^2)) = fun x ↦ x⁻¹/(1+(x⁻¹)^2) := by
    funext x
    by_cases u : x = 0
    · simp [u]
    field_simp
    ring
  rw [E]
  simpa using! h.div (tendsto_const_nhds.add (h.pow 2)) (by norm_num : (1:ℝ)+0^2 ≠ 0)

theorem bell_area : (∫ x, bell x ^ 2) = π/2 := by
  have D (x : ℝ) : HasDerivAt (fun t ↦ t/(1+t^2)) (2*bell x ^ 2 - (1+x^2)⁻¹) x := by
    have h : 0 < 1+x^2 := by positivity
    convert (hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).const_add 1) h.ne' using 1
    simp only [bell,Pi.pow_apply]
    field_simp
    ring
  have V := integral_of_hasDerivAt_of_tendsto
    (f':=fun x ↦ 2*bell x^2-(1+x^2)⁻¹)
    D ((bell_int.const_mul 2).sub integrable_inv_one_add_sq)
    (bell_limit tendsto_inv_atBot_zero) (bell_limit tendsto_inv_atTop_zero)
  rw [integral_sub (bell_int.const_mul 2) integrable_inv_one_add_sq,
    integral_const_mul,integral_univ_inv_one_add_sq] at V
  linarith

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.bell_int
#check @Ruler170.FinitePoly.Tiny.bell_area
#print axioms Ruler170.FinitePoly.Tiny.bell_int
#print axioms Ruler170.FinitePoly.Tiny.bell_area
