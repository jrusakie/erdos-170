module

public import Ruler170.JetNormalize
public import Ruler170.JetProduct

/-! Cambio exacto entre potencias ordinarias y divididas, sin fijar el grado ni la escala. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

abbrev Row := List ℤ
abbrev Knot := ℤ × Row
abbrev Sheet := List Knot

def encode : Row → ℕ → Row
  | [],_ => []
  | a::p,i => (i.factorial:ℤ)*a :: encode p (i+1)

def decode (n : ℕ) : Row → ℕ → Row
  | [],_ => []
  | a::p,i => ((n.factorial / i.factorial : ℕ):ℤ)*a :: decode n p (i+1)

theorem encoded (p : Row) (i : ℕ) (x : ℝ) :
    horner (encode p i) i x = (i.factorial:ℝ)*eval p x := by
  induction p generalizing i with
  | nil => simp [encode,horner,eval]
  | cons a p ih =>
    rw [encode,horner,ih,Nat.factorial_succ,eval]
    push_cast
    field_simp

theorem decoded (n : ℕ) (p : Row) (i : ℕ) (x : ℝ) (h : i+p.length ≤ n) :
    (i.factorial:ℝ)*eval (decode n p i) x = (n.factorial:ℝ)*horner p i x := by
  induction p generalizing i with
  | nil => simp [decode,horner,eval]
  | cons a p ih =>
    rw [List.length_cons] at h
    have d : ((n.factorial / i.factorial : ℕ):ℝ) * (i.factorial:ℝ) = (n.factorial:ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show i ≤ n by omega))
    have q := ih (i+1) (by omega)
    rw [Nat.factorial_succ] at q
    rw [decode,eval,horner]
    simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at q ⊢
    field_simp
    linear_combination (norm := ring) a*((i:ℝ)+1)*d + x*q

def turn : Row → Row
  | [] => []
  | a::p => a::mul (-1) (turn p)

theorem turn_ok (p : Row) (x : ℝ) : eval (turn p) x = eval p (-x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [turn,eval,eval_mul,ih,eval]
    push_cast
    ring

def liftKnot (u : Knot) : Knot := (u.1,encode (translate u.1 u.2) 0)

noncomputable def ray (u : Knot) (x : ℝ) :=
  if (u.1:ℝ) ≤ x then eval u.2 x else 0

noncomputable def beam (u : Knot) (x : ℝ) :=
  if (u.1:ℝ) ≤ x then E u.2 (x-u.1) else 0

def lowerKnot (n : ℕ) (u : Knot) : Knot := (u.1,translate (-u.1) (decode n u.2 0))

theorem lifted (u : Knot) (x : ℝ) : beam (liftKnot u) x = ray u x := by
  simp only [beam,ray,liftKnot,E_eq,encoded,Nat.factorial_zero,Nat.cast_one,one_mul,
    translate_ok,add_sub_cancel]

theorem lowered (n : ℕ) (u : Knot) (x : ℝ) (h : u.2.length ≤ n) :
    ray (lowerKnot n u) x = (n.factorial:ℝ)*beam u x := by
  have H := decoded n u.2 0 (x-u.1) (by simpa using h)
  rw [Nat.factorial_zero,Nat.cast_one,one_mul,← E_eq] at H
  simp only [ray,lowerKnot,beam,translate_ok,Int.cast_neg,neg_add_eq_sub,H]
  split <;> simp

end Ruler170.Rapid
#print axioms Ruler170.Rapid.lifted
#print axioms Ruler170.Rapid.lowered
