module

public import Ruler170.FilterMirror

/-! El segundo y cuarto momentos centrados se recuperan con tres convoluciones. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real

def quad (a x y : ℝ) :=
  1+a^2/2*(y^2-x^2)+a^4/24*(y^4-6*x^2*y^2+5*x^4)

theorem quad_reflect (a x y : ℝ) :
    trunc (a*(x-y)) + trunc (a*(x-(2*x-y))) = quad a x y + quad a x (2*x-y) := by
  unfold trunc quad
  ring

namespace Panel
variable (p : Panel)

def approx (a x : ℝ) := p.K x + a^2/2*p.T x + a^4/24*p.U x

theorem overlap_pair (j : ℕ) (x : ℝ) :
    overlap p.F j x = ∫ y in (0:ℝ)..2*x, y^j*p.pair x y := by
  simp only [overlap,pair,mul_assoc]

theorem K_pair (x : ℝ) : p.K x = ∫ y in (0:ℝ)..2*x, p.pair x y := by
  simp only [K,p.overlap_pair,pow_zero,one_mul]

theorem approx_eq (a x : ℝ) :
    (∫ y in (0:ℝ)..2*x, trunc (a*(x-y))*p.pair x y) = p.approx a x := by
  have E := p.pair_cont x
  have D (f : ℝ → ℝ) (c : Continuous f) : IntervalIntegrable f volume 0 (2*x) :=
    c.intervalIntegrable _ _
  have B : (∫ y in (0:ℝ)..2*x, trunc (a*(x-y))*p.pair x y) =
      ∫ y in (0:ℝ)..2*x, quad a x y*p.pair x y := by
    refine symm_eval (by unfold trunc; fun_prop) (by unfold quad; fun_prop) x ?_
    intro y
    rw [p.pair_flip,← add_mul,← add_mul,quad_reflect]
  rw [B,approx,T,U,p.overlap_pair,p.overlap_pair,p.K_pair]
  simp only [← intervalIntegral.integral_const_mul]
  have A : Continuous (fun y ↦ y^2*p.pair x y) := by fun_prop
  have H : Continuous (fun y ↦ y^4*p.pair x y) := by fun_prop
  rw [← intervalIntegral.integral_sub (D _ A) (D _ (E.const_mul _)),
    ← intervalIntegral.integral_sub (D _ H) (D _ (A.const_mul _)),
    ← intervalIntegral.integral_add (D _ (by fun_prop)) (D _ (by fun_prop))]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (D _ E) (D _ (by fun_prop)),
    ← intervalIntegral.integral_add (D _ (by fun_prop)) (D _ (by fun_prop))]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [quad]
  ring

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.approx_eq
#print axioms Ruler170.FinitePoly.Panel.approx_eq
