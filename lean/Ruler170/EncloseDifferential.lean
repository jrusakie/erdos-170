module

public import Ruler170.EncloseMatch

/-!
# Physical derivative on the curved interval
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

def step : List ℤ → List ℤ
  | [] => []
  | _::s => add s (0 :: step s)

theorem eval_D (z : List ℤ) (x : ℝ) : HasDerivAt (eval z) (eval (step z) x) x := by
  induction z with
  | nil => simpa [eval,step] using hasDerivAt_const x (0:ℝ)
  | cons a t ih =>
    have E : eval (a::t) = fun v ↦ (a:ℝ) + v * eval t v := by funext v; rw [eval]
    rw [E,step,eval_add,eval,Int.cast_zero,zero_add]
    simpa only [one_mul] using! ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)

def up (z : List ℤ) := mul (2*B) (step z)
def value (z : List ℤ) (d : ℤ) (x : ℝ) := eval z (loc x) / d
def P₁ := value (up coeff) (M*width)
def P₂ := value (up (up coeff)) (M*width*width)

theorem loc_D (x : ℝ) : HasDerivAt loc (2*(B:ℝ)/width) x := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' x).const_mul (2*(B:ℝ))).sub_const (B:ℝ)).div_const (width:ℝ))

theorem value_D (z : List ℤ) (d : ℤ) (x : ℝ) :
    HasDerivAt (value z d) (value (up z) (d*width) x) x := by
  have E := ((eval_D z (loc x)).comp x (loc_D x)).div_const (d:ℝ)
  have L : value (up z) (d*width) x = eval (step z) (loc x) * (2*(B:ℝ)/width) / d := by
    rw [value,up,eval_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [L]
  exact E

theorem poly_D (x : ℝ) : HasDerivAt poly (P₁ x) x := value_D coeff M x
theorem P₁_D (x : ℝ) : HasDerivAt P₁ (P₂ x) x := value_D (up coeff) (M*width) x

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.P₁_D
