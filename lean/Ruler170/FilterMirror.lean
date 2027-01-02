module

public import Ruler170.FilterCosh

/-! Reflexión en el punto medio y cota asimétrica del valor absoluto del producto. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real intervalIntegral

theorem flip_side (f : ℝ → ℝ) (x : ℝ) :
    (∫ y in (0:ℝ)..x, f (2*x-y)) = ∫ y in x..2*x, f y := by
  rw [integral_comp_sub_left,sub_zero,two_mul,add_sub_cancel_right]

theorem half (f : ℝ → ℝ) (h : Continuous f) (x : ℝ) :
    (∫ y in (0:ℝ)..2*x, f y) = ∫ y in (0:ℝ)..x, (f y+f (2*x-y)) := by
  have C : Continuous (fun y ↦ f (2*x-y)) := h.comp (continuous_const.sub continuous_id)
  rw [integral_add (h.intervalIntegrable _ _) (C.intervalIntegrable _ _),flip_side,
    integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]

theorem symm_eval {f g : ℝ → ℝ} (h : Continuous f) (k : Continuous g) (x : ℝ)
    (e : ∀ y, f y+f (2*x-y) = g y+g (2*x-y)) :
    (∫ y in (0:ℝ)..2*x, f y) = ∫ y in (0:ℝ)..2*x, g y := by
  rw [half f h,half g k]
  exact integral_congr (fun y _ ↦ e y)

namespace Panel
variable (p : Panel)

def pair (x y : ℝ) := p.F y * p.F (2*x-y)

theorem pair_cont (x : ℝ) : Continuous (p.pair x) :=
  p.F_cont.mul (p.F_cont.comp (continuous_const.sub continuous_id))

theorem pair_flip (x y : ℝ) : p.pair x (2*x-y) = p.pair x y := by
  rw [pair,pair,sub_sub_cancel,mul_comm]

theorem weighted {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..2*x, |p.pair x y|) ≤ p.weight x := by
  have F : Continuous (fun y ↦ (p.F y)^2) := p.F_cont.pow 2
  have G : Continuous (fun y ↦ (p.F (2*x-y))^2) :=
    F.comp (continuous_const.sub continuous_id)
  have J : Continuous (fun y ↦ |p.pair x y|+|p.pair x (2*x-y)|) :=
    (p.pair_cont x).abs.add ((p.pair_cont x).abs.comp (continuous_const.sub continuous_id))
  have L : Continuous (fun y ↦ 128*(p.F y)^2+(1/128:ℝ)*(p.F (2*x-y))^2) :=
    (continuous_const.mul F).add (continuous_const.mul G)
  rw [half _ (p.pair_cont x).abs]
  apply (integral_mono_on hx (J.intervalIntegrable _ _)
    (L.intervalIntegrable _ _) ?_).trans
  · rw [integral_add ((F.const_mul _).intervalIntegrable _ _)
      ((G.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      flip_side (fun y ↦ (p.F y)^2)]
    have H := integral_add_adjacent_intervals (μ:=volume) (F.intervalIntegrable 0 x) (F.intervalIntegrable x (2*x))
    unfold weight area
    linarith only [H]
  intro y _
  rw [p.pair_flip,pair,abs_mul]
  have H := sq_nonneg (128*|p.F y|-|p.F (2*x-y)|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at H
  linarith only [H]

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.symm_eval
#check @Ruler170.FinitePoly.Panel.weighted
#print axioms Ruler170.FinitePoly.symm_eval
#print axioms Ruler170.FinitePoly.Panel.weighted
