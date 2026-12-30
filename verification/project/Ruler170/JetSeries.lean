module

public import Ruler170.EncloseLinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Taylor data in the divided power basis
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def val : List ℤ → ℕ → ℝ → ℝ
  | [],_,_ => 0
  | a::p,i,x => (a:ℝ)*x^i/(i.factorial:ℝ) + val p (i+1) x

def E (p : List ℤ) := val p 0

def horner : List ℤ → ℕ → ℝ → ℝ
  | [],_,_ => 0
  | a::p,i,x => (a:ℝ) + x * horner p (i+1) x / ((i:ℝ)+1)

theorem val_eq (p : List ℤ) (i : ℕ) (x : ℝ) :
    val p i x = x^i / (i.factorial:ℝ) * horner p i x := by
  induction p generalizing i with
  | nil => simp [val,horner]
  | cons a p ih =>
    rw [val,ih,horner,Nat.factorial_succ,pow_succ]
    have K : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
    push_cast
    field_simp

theorem E_eq (p : List ℤ) (x : ℝ) : E p x = horner p 0 x := by
  simp [E,val_eq]

theorem E_zero (a : ℤ) (p : List ℤ) : E (a::p) 0 = a := by
  simp [E_eq,horner]

theorem val_add (p q : List ℤ) (i : ℕ) (x : ℝ) :
    val (add p q) i x = val p i x + val q i x := by
  induction p generalizing q i with
  | nil => rw [add,val,zero_add]
  | cons a p ih =>
    cases q with
    | nil => rw [add,show val [] i x = 0 from rfl,add_zero]
    | cons b q =>
      rw [add,val,ih,val,val,Int.cast_add]
      ring

theorem val_mul (k : ℤ) (p : List ℤ) (i : ℕ) (x : ℝ) :
    val (mul k p) i x = k*val p i x := by
  induction p generalizing i with
  | nil => simp [mul,val]
  | cons a p ih =>
    change val (k*a::mul k p) i x = _
    rw [val,val,Int.cast_mul,ih]
    ring

theorem E_add (p q : List ℤ) (x : ℝ) :
    E (add p q) x = E p x + E q x := val_add _ _ _ _

theorem E_mul (k : ℤ) (p : List ℤ) (x : ℝ) :
    E (mul k p) x = k*E p x := val_mul _ _ _ _

end

end Ruler170.Jets
#print axioms Ruler170.Jets.E_add
