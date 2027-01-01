/-
Copyright 2026 Nicolas Fernando Martini, Apache-2.0.
Adapted from AutocorrRulers/Packed.lean at 46529002aa9eb167ed71b7ffe0e2e73f70f68da8.
Changes here include a 96-bit radix, a direct proof on digits and a 400-entry projection.
See licenses/Martini-LICENSE, licenses/Martini-NOTICE.
-/
module

public import Ruler170.LanesDigits

/-!
# Reversing the row of a Hankel product
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

def rev : ℕ → ℕ → ℕ
  | 0, x => x
  | d+1, x =>
    let w := 96*2^d
    let a := x >>> w
    let b := x - (a <<< w)
    (rev d b <<< w) + rev d a

def readRev (u : ℕ) := rev 9 u >>> (96 * 112)

theorem top_half {n x : ℕ} (a : x < R^(n+n)) : x / R^n < R^n := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos pos _),← pow_add]
  exact a

theorem rev_eq (d x : ℕ) : rev (d+1) x =
    rev d (x / R^(2^d)) + R^(2^d)*rev d (x % R^(2^d)) := by
  rw [rev]
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,R,pow_mul,Nat.mod_eq_sub_div_mul]
  ac_rfl

theorem concatenate {n a b : ℕ} (ha : a < R^n) (hb : b < R^n) :
    a + R^n*b < R^(n+n) ∧ ∀ i < n+n,
    digit (a+R^n*b) i = if i < n then digit a i else digit b (i-n) := by
  constructor
  · rw [pow_add]
    have w := Nat.mul_le_mul_left (R^n) (show b+1 ≤ R^n from hb)
    rw [mul_add,mul_one] at w
    omega
  intro i _
  split
  · next h => rw [← low h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · next h =>
    have e : digit (a+R^n*b) i = digit ((a+R^n*b)/R^n) (i-n) := by
      rw [high,Nat.add_sub_of_le (by omega : n ≤ i)]
    rw [e,Nat.add_mul_div_left _ _ (pow_pos pos _),Nat.div_eq_of_lt ha,zero_add]

theorem rev_sound (d x : ℕ) (p : x < R^(2^d)) :
    rev d x < R^(2^d) ∧ ∀ i < 2^d, digit (rev d x) i = digit x (2^d-1-i) := by
  induction d generalizing x with
  | zero =>
    refine ⟨p,fun i hi ↦ ?_⟩
    rw [rev,show 2^0-1-i=i by omega]
  | succ d ih =>
    rw [pow_succ,mul_two] at p ⊢
    have a := ih _ (top_half p)
    have b := ih _ (Nat.mod_lt x (pow_pos pos (2^d)))
    rw [rev_eq]
    have h := concatenate a.1 b.1
    refine ⟨h.1,fun i hi ↦ ?_⟩
    rw [h.2 i hi]
    split
    · next c =>
      rw [a.2 i c,high]
      congr 1
      omega
    · next c =>
      have l : i-2^d < 2^d := by omega
      have m : 2^d-1-(i-2^d) < 2^d := by have := Nat.two_pow_pos d; omega
      rw [b.2 _ l,low m]
      congr 1
      omega

theorem split_at (x i : ℕ) : x >>> (96*i) = x / R^i := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,R]

theorem row_reverse {x : ℕ} (a : x < R^400) :
    readRev x < R^400 ∧ ∀ i < 400, digit (readRev x) i = digit x (399-i) := by
  have E := rev_sound 9 x (a.trans_le (by decide +kernel))
  have F : readRev x = rev 9 x / R^112 := split_at _ _
  rw [F]
  refine ⟨?_,fun i hi ↦ ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (pow_pos pos _),← pow_add]
    rw [show (400:ℕ)+112 = 2^9 by decide]
    exact E.1
  rw [high,E.2 _ (by omega)]
  congr 1
  omega

end Ruler170.Lanes
#print axioms Ruler170.Lanes.rev_sound
