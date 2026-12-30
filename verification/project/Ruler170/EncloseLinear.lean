module

public import Ruler170.EncloseBudget

/-!
# Integer linear combinations and a linear substitution

The reference quintic will be subtracted before enclosure.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

def add : List ℤ → List ℤ → List ℤ
  | [],p => p
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::add p q

def mul (k : ℤ) (p : List ℤ) := p.map (fun x ↦ k*x)

theorem eval_add (p q : List ℤ) (x : ℝ) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => rw [add,eval,zero_add]
  | cons a p ih =>
    cases q with
    | nil => rw [add,show eval [] x = 0 from rfl,add_zero]
    | cons b q =>
      rw [add,eval,ih,eval,eval,Int.cast_add]
      ring

theorem eval_mul (k : ℤ) (p : List ℤ) (x : ℝ) : eval (mul k p) x = k*eval p x := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih =>
    change eval (k*a::mul k p) x = _
    rw [eval,eval,Int.cast_mul,ih]
    ring

def comb (c a b : ℤ) (p : List ℤ) :=
  add [c] (add (mul a p) (0::mul b p))

theorem eval_comb (c a b : ℤ) (p : List ℤ) (x : ℝ) :
    eval (comb c a b p) x = c + (a+b*x)*eval p x := by
  simp only [comb,eval_add,eval_mul,eval,Int.cast_zero]
  ring

def qpoly (a b s : ℤ) :=
  let step (c : ℤ) := comb c a b
  step (1110*s^5) (step (928*s^4) (step (-352*s^3)
    (step (-149*s^2) (step (50*s) [9]))))

theorem eval_poly (a b s : ℤ) (x y : ℝ) (e : (a:ℝ)+b*x = (s:ℝ)*y) :
    eval (qpoly a b s) x = (1000*(s:ℝ)^5)*quintic y := by
  simp only [qpoly,eval_comb,e,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,
    eval,quintic]
  norm_num
  ring

end Ruler170.Enclose
#print axioms Ruler170.Enclose.eval_poly
