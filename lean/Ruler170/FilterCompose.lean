module

public import Ruler170.FilterSquares

/-! Sustituciones y primitive de un cuadrado definidas por identidades enteras. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def insert (x : Code) : List ℤ → Code
  | [] => C 0
  | a::p => C a+x*insert x p

def value (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a + x*value x p

theorem insert_rep {x y : ℝ} {a : Code} (h : Rep x a y) (p : List ℤ) :
    Rep x (insert a p) (eval p y) := by
  induction p with
  | nil => simpa [eval,insert] using rep_C x 0
  | cons c p ih => rw [insert,eval];exact (rep_C _ _).plus (h.times ih)

theorem value_cast (x : ℤ) (p : List ℤ) : (value x p:ℝ) = eval p x := by
  induction p with
  | nil => simp [eval,value]
  | cons c p ih => rw [value,Int.cast_add,Int.cast_mul,ih,eval]

def deriv : List ℤ → ℤ → List ℤ
  | [],_ => []
  | a::p,k => k*a :: deriv p (k+1)

theorem deriv_eval (p : List ℤ) (k : ℤ) (x : ℝ) :
    eval (deriv p (k+1)) x = eval (deriv p k) x + eval p x := by
  induction p generalizing k with
  | nil => simp [deriv,eval]
  | cons a p ih =>
    rw [deriv,deriv,eval,eval,eval,ih,Int.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_one]
    ring

theorem eval_D (p : List ℤ) (a : ℤ) (x : ℝ) :
    HasDerivAt (eval (a::p)) (eval (deriv p 1) x) x := by
  induction p generalizing a with
  | nil => simpa [eval,deriv] using hasDerivAt_const x (a:ℝ)
  | cons b p ih =>
    have H := ((hasDerivAt_id' x).mul (ih b)).const_add (a:ℝ)
    have E : eval (a::b::p) = fun t ↦ (a:ℝ)+t*eval (b::p) t := by funext; rw [eval]
    rw [E]
    convert H using 1
    rw [deriv,eval,deriv_eval,eval,Int.cast_mul,Int.cast_one]
    ring

theorem eval_cont (p : List ℤ) : Continuous (eval p) := by
  cases p with
  | nil => exact continuous_const
  | cons a p => exact continuous_iff_continuousAt.mpr fun x ↦ (eval_D p a x).continuousAt

def primitive (p q : List ℤ) (m : ℤ) :=
  equal (C m*(code p*code p)) (code (deriv q 1))

theorem primitive_eq {p q : List ℤ} {m : ℤ} (e : primitive p q m = true) (t : ℝ) :
    (m:ℝ) * (∫ x in (0:ℝ)..t, (eval p x)^2) = eval (0::q) t := by
  have E (x : ℝ) : (m:ℝ)*(eval p x)^2 = eval (deriv q 1) x := by
    rw [sq]
    exact ((rep_C _ _).times ((rep _ _).times (rep _ _))).eq (rep _ _) e
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [E]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ eval_D q 0 x)
    ((eval_cont _).intervalIntegrable _ _)]
  simp [eval]

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.eval_D
#check @Ruler170.FinitePoly.primitive_eq
#print axioms Ruler170.FinitePoly.eval_D
#print axioms Ruler170.FinitePoly.primitive_eq
