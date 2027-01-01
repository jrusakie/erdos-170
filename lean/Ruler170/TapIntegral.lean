module

public import Ruler170.TapPrimitives
public import Ruler170.JointPolynomial

/-! Integración entera de los polinomios de un panel en su carta original. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

/-- Las cuatro integraciones de una lista de longitud ≤ 28 usan divisores hasta 31. -/
def factorial : ℤ := Nat.factorial 32

def nextDen (d : ℤ) := d * (2*(B:ℤ)*factorial)

def raiseList (a : ℤ) (n : ℕ) : List ℤ → List ℤ
  | [] => []
  | c::cs => c * a * (factorial / (n+1:ℤ)) :: raiseList a (n+1) cs

def integrate (p : Panel) (e : ℤ) (z : List ℤ) :=
  let v := raiseList (extent p) 0 z
  (e + leftValue v)::v

theorem raise_len (a : ℤ) (n : ℕ) (z : List ℤ) :
    (raiseList a n z).length = z.length := by
  induction z generalizing n with
  | nil => rfl
  | cons c cs ih => rw [raiseList,List.length_cons,ih,List.length_cons]

theorem integrate_len (p : Panel) (e : ℤ) (z : List ℤ) :
    (integrate p e z).length = z.length + 1 := by
  simp only [integrate,List.length_cons,raise_len]

theorem term_eq {n : ℕ} (h : n+1 ≤ 32) (c a : ℤ) :
    ((n:ℝ)+1) * ((c*a*(factorial / (n+1:ℤ)):ℤ):ℝ) = (a:ℝ)*factorial*c := by
  have E : ((n:ℤ)+1) ∣ factorial := by
    unfold factorial
    exact_mod_cast Nat.dvd_factorial (Nat.succ_pos n) h
  have eq : ((n:ℤ)+1) * (c*a*(factorial / (n+1:ℤ))) = a*factorial*c := by
    rw [mul_left_comm,Int.mul_ediv_cancel' E]
    ring
  exact_mod_cast eq

theorem eval_raise (a : ℤ) (n : ℕ) (z : List ℤ) (h : n + z.length ≤ 32)
    (x : ℝ) (e : ℤ) :
    eval (Enclose.step (e::raiseList a n z)) x + n * eval (raiseList a n z) x =
      (a:ℝ)*factorial*eval z x := by
  induction z generalizing n e with
  | nil => simp [Enclose.step,raiseList,eval_add,eval]
  | cons c cs ih =>
    rw [List.length_cons] at h
    let k := c*a*(factorial / (n+1:ℤ))
    have R := ih (n+1) (by omega) k
    rw [Nat.cast_add,Nat.cast_one] at R
    rw [Enclose.step,eval_add,eval,Int.cast_zero,raiseList,eval,eval]
    change (k:ℝ) + x * eval (raiseList a (n+1) cs) x +
      (0 + x * eval (Enclose.step (k::raiseList a (n+1) cs)) x) +
      n * (k + x * eval (raiseList a (n+1) cs) x) =
        (a:ℝ) * factorial * (c + x * eval cs x)
    linear_combination x*R + term_eq (show n+1 ≤ 32 by omega) c a

def readPoly (d : ℤ) (p : Panel) (z : List ℤ) (x : ℝ) := eval z (arg p x) / d

theorem integral_D {p : Panel} (v : p.valid = true) (d e : ℤ)
    (z : List ℤ) (h : z.length ≤ 32) (x : ℝ) :
    HasDerivAt (readPoly (nextDen d) p (integrate p e z)) (readPoly d p z x) x := by
  have C : eval (Enclose.step (integrate p e z)) (arg p x) =
      (extent p:ℝ)*factorial*eval z (arg p x) := by
    simpa only [integrate,Nat.cast_zero,zero_mul,add_zero] using
      eval_raise (extent p) 0 z (by omega) (arg p x) (e + leftValue (raiseList (extent p) 0 z))
  have D := ((eval_D (integrate p e z) (arg p x)).comp x (chart_D p x)).div_const (nextDen d:ℝ)
  rw [C] at D
  have eq : (extent p:ℝ)*factorial*eval z (arg p x)*(2*(B:ℝ)/extent p)/nextDen d =
      readPoly d p z x := by
    have H := base_pos
    have F := extent_pos v
    have W : 0 < (factorial:ℝ) := by
      unfold factorial
      exact_mod_cast Nat.factorial_pos 32
    rw [readPoly,nextDen,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      div_mul_eq_div_div]
    field_simp
  rw [eq] at D
  exact D

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.integral_D
#check @Cubic.eval_raise
#print axioms Cubic.integral_D
#print axioms Cubic.eval_raise
