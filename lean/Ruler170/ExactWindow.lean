module

public import Ruler170.ExactOutput
public import Ruler170.ReadAll

/-!
# A dyadic interval computed from the normalized panels

This certificate does not take any digits of the answer as input.
It deals with the original arithmetic series, not just its regrouping.
-/

@[expose] public section
namespace Ruler170.Exact.Window
open Bands Short

def size : ℕ := 2^138

def bucket : ℕ := ⌊start*size⌋₊

def rounded (x d n : ℕ) := (2^n*x + d/2)/d

def test (x d last : ℕ) : ℕ → ℕ → Bool
  | 0,n => if n ≤ last then decide (Margins (2^n) (rounded x d n) x d) else true
  | k+1,n => test x d last k n && test x d last k (n+2^k)

theorem at_row (x d last k i n : ℕ) (lo : i ≤ n) (hi : n < i + 2^k)
    (u : n ≤ last) (h : test x d last k i = true) :
    Margins (2^n) (rounded x d n) x d := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero] at hi
    have e : i = n := by omega
    subst i
    simpa [test,u] using h
  | succ k ih =>
    rw [pow_succ] at hi
    rw [test,Bool.and_eq_true] at h
    rcases lt_or_ge n (i+2^k) with g|g
    · exact ih i lo g h.1
    · exact ih (i+2^k) g (by omega) h.2

theorem around :
    (bucket:ℚ)/size < start-shortError ∧
    start+shortError < ((bucket:ℚ)+1)/size := by decide +kernel

theorem rows : test bucket size 135 8 0 = true := by decide +kernel

def early (n : ℕ) := rounded bucket size n

theorem certified (n : ℕ) (hn : n ≤ 135) :
    Margins (2^n) (early n) bucket size :=
  at_row _ _ _ _ _ _ (by omega) (by omega) hn rows

end Ruler170.Exact.Window
#print axioms Ruler170.Exact.Window.around
#print axioms Ruler170.Exact.Window.rows
