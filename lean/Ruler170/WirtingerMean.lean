module

public import Ruler170.WirtingerPrimitive

/-!
# The mean zero inequality with the sharp constant

Use the primitive of a zero-mean function in the Dirichlet bound,
then use integration by parts and one ordinary square.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem mean_parts (h : a ≤ b) (J : IntervalIntegrable g volume a b)
    (e : Changes a b f g) (z : ∫ t in a..b, f t = 0) :
    (∫ x in a..b, f x ^ 2) = -(∫ x in a..b, g x * prim a f x) := by
  have E := e.continuous h J
  have I := E.intervalIntegrable_of_Icc (μ := volume) h
  rw [← parts I J z]
  have F : (∫ x in a..b, prim a g x * f x) =
      ∫ x in a..b, f x ^ 2 - f a * f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [← e _ (by rwa [uIcc_of_le h] at hx)]
    ring
  have sq : IntervalIntegrable (fun x ↦ f x^2) volume a b := (E.pow 2).intervalIntegrable_of_Icc h
  rw [F,intervalIntegral.integral_sub sq
    (I.const_mul _),intervalIntegral.integral_const_mul,z,mul_zero,sub_zero]

theorem square_bound (h : a ≤ b) (J : IntervalIntegrable g volume a b)
    (r : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (I : IntervalIntegrable f volume a b) (q : ℝ) :
    -(2*q^2) * (∫ x in a..b, g x * prim a f x) ≤
    (∫ x in a..b, g x ^ 2) + q^4 * (∫ x in a..b, prim a f x ^ 2) := by
  have P := (ac I).continuousOn
  have m := J.mul_continuousOn P
  have n := (P.pow 2).intervalIntegrable (μ := volume)
  have E := intervalIntegral.integral_mono_on h (m.const_mul (-(2*q^2)))
    (r.add (n.const_mul (q^4))) (fun x _ ↦ by
      change -(2*q^2) * (g x*prim a f x) ≤ g x^2 + q^4*(prim a f x^2)
      linarith only [sq_nonneg (g x + q^2 * prim a f x)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add r (n.const_mul _),
    intervalIntegral.integral_const_mul] at E
  exact E

theorem mean_zero (h : a < b) (J : IntervalIntegrable g volume a b)
    (r : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (e : Changes a b f g) (z : ∫ t in a..b, f t = 0) :
    (∫ x in a..b, f x ^ 2) ≤ ((b-a)/π)^2 * (∫ x in a..b, g x ^ 2) := by
  have E := e.continuous h.le J
  have I := E.intervalIntegrable_of_Icc (μ := volume) h.le
  have K := dirichlet h (cont h.le I) E (inside E) (by simp [prim]) z
  have L := mul_le_mul_of_nonneg_left K (sq_nonneg (π/(b-a)))
  have P := square_bound h.le J r I (π/(b-a))
  have D := mean_parts h.le J e z
  have R : (π/(b-a))^2 * (∫ x in a..b, f x ^ 2) ≤ ∫ x in a..b, g x ^ 2 := by
    linarith only [L,P,congrArg (fun y ↦ (π/(b-a))^2*y) D]
  rw [← inv_div,inv_pow,le_inv_mul_iff₀ (by exact pow_pos (div_pos pi_pos (sub_pos.mpr h)) 2)]
  exact R

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.mean_zero
