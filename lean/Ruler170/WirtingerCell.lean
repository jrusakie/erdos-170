module

public import Ruler170.WirtingerMean

/-!
# Removing the constant in an arbitrary cell
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

variable {a b : ℝ} {f g : ℝ → ℝ}

def average (a b : ℝ) (f : ℝ → ℝ) := (∫ x in a..b, f x)/(b-a)

theorem constant (h : a < b) (I : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x - average a b f) = 0 := by
  rw [intervalIntegral.integral_sub I intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,average,mul_div_cancel₀ _ (sub_pos.mpr h).ne',sub_self]

theorem variance (h : a < b) (I : IntervalIntegrable f volume a b)
    (J : IntervalIntegrable (fun x ↦ f x^2) volume a b) :
    (∫ x in a..b, (f x-average a b f)^2) =
      (∫ x in a..b, f x ^ 2) - ((∫ x in a..b, f x) / √(b-a)) ^ 2 := by
  let c := average a b f
  have E : (fun x ↦ (f x-c)^2) = fun x ↦ f x^2 - (2*c)*f x + c^2 :=
    funext fun x ↦ by ring
  change (∫ x in a..b, (f x-c)^2) = _
  rw [E,intervalIntegral.integral_add (J.sub (I.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub J (I.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,div_pow,sq_sqrt (sub_pos.mpr h).le]
  have z := (sub_pos.mpr h).ne'
  unfold c average
  field_simp
  ring

theorem deviations (h : a < b) (e : Changes a b f g) (I : IntervalIntegrable g volume a b)
    (J : IntervalIntegrable (fun x ↦ g x^2) volume a b) :
    (∫ x in a..b, f x ^ 2) - ((∫ x in a..b, f x) / √(b-a)) ^ 2 ≤
      ((b-a)/π)^2 * (∫ x in a..b, g x ^ 2) := by
  have E := e.continuous h.le I
  have K := E.intervalIntegrable_of_Icc (μ := volume) h.le
  have H : Changes a b (fun x ↦ f x-average a b f) g := by
    intro x hx
    dsimp only
    rw [sub_sub_sub_cancel_right,e x hx]
  rw [← variance h K ((E.pow 2).intervalIntegrable_of_Icc h.le)]
  exact mean_zero h I J H (constant h K)

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.deviations
