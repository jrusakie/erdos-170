module

public import Ruler170.TinyInversion

/-! Las tres potencias de x por integración por partes en [0,1]. -/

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

def f := image 0 (Q 0)

theorem f_eq : f = baseQ.image := by rw [f,image_zero,Sheet.image,profile_eq]

theorem f_cont : Continuous f := image_cont (Q_cont 0) (by decide : 0 ≤ (1:ℕ))

theorem f_even (x : ℝ) : f (-x) = f x := by
  simp [f,image,trig,neg_mul,cos_neg]

theorem f_tail {x : ℝ} (h : 150 ≤ x) : 0 ≤ f x ∧ f x ≤ 6.4/x^4 :=
  f_eq.symm ▸ q_far h

theorem sine_D {j : ℕ} (h : j ≤ 3) (x : ℝ) :
    image 1 (Q (j+1)) x = -x * image 0 (Q j) x := by
  have B := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=Q j) (u':=Q (j+1)) (v:=fun t ↦ sin (x*t)) (v':=fun t ↦ cos (x*t)*x)
    (a:=(0:ℝ)) (b:=1) (fun t _ ↦ Q_D j t)
    (fun t _ ↦ by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul x).sin)
    ((Q_cont _).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Q_end h,mul_zero,sin_zero,zero_mul,sub_zero,zero_sub,← mul_assoc,
    intervalIntegral.integral_mul_const] at B
  simp only [image,trig,show (1:ℕ) ≠ 0 by decide,ite_false,ite_true]
  linear_combination B / π

theorem image_one : image 1 (Q 1) = fun x ↦ -x * f x :=
  funext (sine_D (j:=0) (by decide))

theorem image_two : image 0 (Q 2) = fun x ↦ -(x^2 * f x) := by
  funext x
  have B := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=Q 1) (u':=Q 2) (v:=fun t ↦ cos (x*t)) (v':=fun t ↦ -sin (x*t)*x)
    (a:=(0:ℝ)) (b:=1) (fun t _ ↦ Q_D 1 t)
    (fun t _ ↦ by simpa only [mul_one,neg_mul] using ((hasDerivAt_id' t).const_mul x).cos)
    ((Q_cont 2).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Q_end (show (1:ℕ) ≤ 3 by decide),Q_head.2.1,zero_mul,sub_zero,zero_sub,
    ← mul_assoc,intervalIntegral.integral_mul_const,mul_neg,intervalIntegral.integral_neg] at B
  have Y : image 0 (Q 2) x = x * image 1 (Q 1) x := by
    simp only [image,trig,show (1:ℕ) ≠ 0 by decide,ite_false,ite_true]
    linear_combination B / π
  rw [Y,image_one]
  ring

theorem image_three : image 1 (Q 3) = fun x ↦ x^3 * f x := by
  funext x
  rw [sine_D (j:=2) (by decide), image_two]
  ring

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.f_tail
#check @Ruler170.FinitePoly.Tiny.image_one
#check @Ruler170.FinitePoly.Tiny.image_two
#check @Ruler170.FinitePoly.Tiny.image_three
#print axioms Ruler170.FinitePoly.Tiny.f_tail
#print axioms Ruler170.FinitePoly.Tiny.image_one
#print axioms Ruler170.FinitePoly.Tiny.image_two
#print axioms Ruler170.FinitePoly.Tiny.image_three
