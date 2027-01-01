module

public import Mathlib.Tactic

/-!
# Subdivision for Bernstein polynomials

Only the first n+1 entries of a row of degree n are used.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Bernstein

abbrev Row := ℕ → ℝ

def advance (x : ℝ) (p : Row) (i : ℕ) := (1-x)*p i+x*p (i+1)

def atZero : ℕ → ℝ → Row → ℝ
  | 0,_,p => p 0
  | n+1,x,p => atZero n x (advance x p)

def drop (p : Row) (i j : ℕ) := p (i+j)

def left (p : Row) (i : ℕ) := atZero i (1/2) p
def right (n : ℕ) (p : Row) (i : ℕ) := atZero (n-i) (1/2) (drop p i)

variable {n : ℕ} {x : ℝ} {p q : Row}

theorem mono (u : x ∈ Icc (0:ℝ) 1) (e : ∀ i ≤ n, p i ≤ q i) :
    atZero n x p ≤ atZero n x q := by
  induction n generalizing p q with
  | zero => exact e 0 le_rfl
  | succ n ih =>
    rw [atZero,atZero]
    exact ih fun i h ↦ add_le_add (mul_le_mul_of_nonneg_left (e i (by omega))
      (sub_nonneg.mpr u.2)) (mul_le_mul_of_nonneg_left (e (i+1) (by omega)) u.1)

theorem agree (e : ∀ i ≤ n, p i = q i) : atZero n x p = atZero n x q := by
  induction n generalizing p q with
  | zero => exact e 0 le_rfl
  | succ n ih =>
    rw [atZero,atZero]
    apply ih
    intro i h
    rw [advance,advance,e i (by omega),e (i+1) (by omega)]

theorem constant_row (n : ℕ) (x c : ℝ) : atZero n x (fun _ ↦ c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : advance x (fun _ ↦ c) = fun _ ↦ c := by ext; simp [advance]; ring
    rw [atZero,e,ih]

theorem commute (x y : ℝ) (p : Row) :
    advance x (advance y p) = advance y (advance x p) := by
  ext i
  simp only [advance]
  ring

theorem next (n : ℕ) (x y : ℝ) (p : Row) :
    atZero n x (advance y p) =
      (1-y)*atZero n x p + y*atZero n x (drop p 1) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have e : advance x (drop p 1) = drop (advance x p) 1 := by
      ext i
      simp only [drop,advance,add_assoc]
    rw [atZero,commute,ih,atZero,atZero,e]

theorem bisect_left (n : ℕ) (x : ℝ) (p : Row) :
    atZero n x (left p) = atZero n (x/2) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have e : advance x (left p) = left (advance (x/2) p) := by
      ext i
      simp only [advance,left,atZero]
      rw [next,next]
      ring
    rw [atZero,e,ih,atZero]

theorem bisect_right (n : ℕ) (x : ℝ) (p : Row) :
    atZero n x (right n p) = atZero n ((1+x)/2) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [atZero,atZero,← ih]
    apply agree
    intro i hi
    have e : drop p (i+1) = drop (drop p i) 1 := by
      ext k
      simp only [drop,add_assoc]
    have w : drop (advance ((1+x)/2) p) i = advance ((1+x)/2) (drop p i) := by
      ext k
      simp only [drop,advance,add_assoc]
    rw [advance,right,right,right,show n+1-i=n-i+1 by omega,
      show n+1-(i+1)=n-i by omega,atZero,w,e,next,next]
    ring

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.bisect_left
#print axioms Ruler170.Bernstein.bisect_right
