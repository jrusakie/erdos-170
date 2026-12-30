module

public import Ruler170.FilterTaylor

/-! Peso coseno hiperbólico sobre el solapamiento completo, incluidos los factores firmados. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real

namespace Panel
variable (p : Panel)

def mid (a x : ℝ) :=
  ∫ y in (0:ℝ)..2*x, cosh (a*(x-y))*p.pair x y

theorem mid_eq (a x : ℝ) :
    (∫ y in (0:ℝ)..2*x, exp (a*(x-y))*p.pair x y) = p.mid a x := by
  have E := p.pair_cont x
  unfold mid
  refine symm_eval (by fun_prop) (by fun_prop) x ?_
  intro y
  rw [p.pair_flip,show a*(x-(2*x-y)) = -(a*(x-y)) by ring,cosh_neg,cosh_eq]
  ring

theorem mid_err {a x : ℝ} (l : a ∈ Icc (0:ℝ) 0.22) (h : x ∈ Icc (0:ℝ) 1) :
    |p.mid a x-p.approx a x| ≤ theta a^2*p.error x := by
  have E := p.pair_cont x
  have Z := h.1
  have o : 0 ≤ 2*x := by positivity
  have H : Continuous (fun y ↦ cosh (a*(x-y))*p.pair x y) := by fun_prop
  have J : Continuous (fun y ↦ trunc (a*(x-y))*p.pair x y) := by unfold trunc; fun_prop
  let c := theta a^2*(0.00000016*x^6)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [mid,← p.approx_eq,← intervalIntegral.integral_sub
    (H.intervalIntegrable _ _) (J.intervalIntegrable _ _),error,← mul_assoc]
  apply (intervalIntegral.abs_integral_le_integral_abs o).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.weighted Z) hc)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on o
    ((H.sub J).abs.intervalIntegrable _ _) ((E.abs.const_mul c).intervalIntegrable _ _)
  intro y hy
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (tilt_cost l h (abs_le.mpr
    ⟨by linarith only [hy.2],by linarith only [hy.1]⟩)) (abs_nonneg _)

theorem blend (a x : ℝ) :
    p.approx a x = (1-theta a)^2*p.K x + 2*theta a*(1-theta a)*p.center x +
      theta a^2*p.edge x := by
  unfold approx theta center edge
  ring

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.mid_eq
#check @Ruler170.FinitePoly.Panel.mid_err
#check @Ruler170.FinitePoly.Panel.blend
#print axioms Ruler170.FinitePoly.Panel.mid_eq
#print axioms Ruler170.FinitePoly.Panel.mid_err
#print axioms Ruler170.FinitePoly.Panel.blend
