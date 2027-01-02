module

public import Ruler170.JetDerivative

/-!
# Convolution in the divided power basis

The identity comes from a single integration by parts per coefficient.
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def times : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::p,q => add (mul a (0::q)) (times p (0::q))

theorem product (p q : List ℤ) (t : ℝ) :
    (∫ x in (0:ℝ)..t, E p x * E q (t-x)) = E (times p q) t := by
  induction p generalizing q with
  | nil =>
    have H : E [] = fun _ ↦ 0 := rfl
    simp [times,H]
  | cons a p ih =>
    have C : Continuous (fun x ↦ E q (t-x)) :=
      (E_cont q).comp (continuous_const.sub continuous_id)
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u:=E (a::p)) (u':=E p) (v:=fun x ↦ -E (0::q) (t-x)) (v':=fun x ↦ E q (t-x))
      (fun x _ ↦ E_D a p x) (fun x _ ↦ E_negD q t x)
      ((E_cont p).intervalIntegrable 0 t) (C.intervalIntegrable _ _)
    rw [H,times,E_add,E_mul,sub_self,E_zero,E_zero,sub_zero]
    simp only [mul_neg,intervalIntegral.integral_neg,ih,Int.cast_zero]
    ring

end

end Ruler170.Jets
#print axioms Ruler170.Jets.product
