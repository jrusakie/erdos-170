module

public import Ruler170.GramRange

/-!
# Canonical digits of the signed difference

Use a natural remainder even when A < D. The reconstruction adapts
LanesDigits.recover to varying bases. The wide-digit method there is
credited to Nicolas Fernando Martini.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits

def remainder (B n A D : ℕ) : ℕ := (A + (B^n - D % B^n)) % B^n

def digit (B X d : ℕ) : ℕ := X / B^d % B

def packNat (B n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ d ∈ range n, f d * B^d

variable {B : ℕ}

theorem remainder_lt (p : 0 < B) (n A D : ℕ) : remainder B n A D < B^n :=
  Nat.mod_lt _ (pow_pos p n)

/-- The subtrahend in the only natural subtraction is strictly below B^n. -/
theorem cast_remainder (p : 0 < B) (n A D : ℕ) :
    (remainder B n A D : ℤ) = ((A : ℤ) - (D : ℤ)) % (B : ℤ)^n := by
  have small : D % B^n < B^n := Nat.mod_lt _ (pow_pos p n)
  rw [remainder,Int.natCast_mod,Int.natCast_add,Int.natCast_sub small.le,
    Int.natCast_mod,Nat.cast_pow]
  have z : (B : ℤ)^n ≡ 0 [ZMOD (B : ℤ)^n] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have e := (z.sub (Int.mod_modEq D ((B : ℤ)^n))).add_left (A : ℤ)
  rw [zero_sub,← sub_eq_add_neg] at e
  exact e.eq

theorem digit_succ (B X d : ℕ) : digit B X (d+1) = digit B (X/B) d := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

theorem subword (B X d : ℕ) : digit B X d = X % B^(d+1) / B^d := by
  rw [digit,pow_succ,Nat.mod_mul_right_div_self]

theorem recover (B X n : ℕ) : packNat B n (digit B X) = X % B^n := by
  unfold packNat
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ,ih,subword,mul_comm]
    have e := Nat.mod_add_div (X % B^(n+1)) (B^n)
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow B (Nat.le_succ n))] at e

theorem cast_packNat (B n : ℕ) (f : ℕ → ℕ) :
    (packNat B n f : ℤ) = pack B n (fun d ↦ (f d : ℤ)) := by
  simp only [packNat,pack,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem read_remainder (p : 0 < B) (n A D : ℕ) :
    pack B n (fun d ↦ (digit B (remainder B n A D) d : ℤ)) =
      ((A : ℤ) - (D : ℤ)) % (B : ℤ)^n := by
  rw [← cast_packNat,recover,Nat.mod_eq_of_lt (remainder_lt p n A D),cast_remainder p]

/-- X % B holds the diagonal and X / B holds the n-1 off-diagonal digits. -/
structure Comparisons (B n X : ℕ) (b c : ℤ) : Prop where
  diagonal : 1416*b + 1416*c ≤ ((X % B : ℕ) : ℤ)
  half : 2 * (X % B) < B
  rest : ∀ d < n-1, (digit B (X/B) d : ℤ) < 2*c

theorem Comparisons.reading {n A D : ℕ} {r : ℕ → ℤ} {b c : ℤ} (p : 0 < B)
    (model : ((A : ℤ) - (D : ℤ)) ≡ pack B n (fun d ↦ r d + c) [ZMOD (B : ℤ)^n])
    (h : Comparisons B n (remainder B n A D) b c) :
    Reading B b c n r A D (digit B (remainder B n A D)) := by
  refine ⟨model,read_remainder p n A D,?_,?_,?_⟩
  · simpa only [digit,pow_zero,Nat.div_one] using h.diagonal
  · rw [digit,pow_zero,Nat.div_one]
    exact_mod_cast h.half
  rintro (_|d) hd hn
  · omega
  rw [digit_succ]
  exact h.rest d (by omega)

end Ruler170.Gram.Digits

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

theorem UpperTest.of_canonical {M : Form} {H L : Cell → Cell → ℤ} {B : ℕ} {b c : ℤ}
    (base : 2^72 ≤ B) (shift : 0 ≤ c ∧ c ≤ 2^32)
    (hH : ∀ i j, i ≤ j → |H i j| ≤ 2^70) (hL : ∀ i k, |L i k| ≤ 2^28)
    (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ (b : ℝ))
    (rows : ∀ i : Cell, ∃ A D : ℕ,
      ((A : ℤ) - (D : ℤ)) ≡ pack B (1416-i.val) (fun d ↦ residualRow H L i d + c)
        [ZMOD (B : ℤ)^(1416-i.val)] ∧
      Comparisons B (1416-i.val) (remainder B (1416-i.val) A D) b c) :
    UpperTest M := by
  have p : 0 < B := lt_of_lt_of_le (by norm_num) base
  apply UpperTest.of_readings (B := B) (by exact_mod_cast base) shift hH hL e
  intro i
  obtain ⟨A,D,m,h⟩ := rows i
  exact ⟨A,D,_,h.reading p m⟩

end Ruler170.Wirtinger.Trace

#check @Ruler170.Gram.Digits.cast_remainder
#check @Ruler170.Gram.Digits.recover
#check @Ruler170.Gram.Digits.read_remainder
#print Ruler170.Gram.Digits.Comparisons
#check @Ruler170.Gram.Digits.Comparisons.reading
#check @Ruler170.Wirtinger.Trace.UpperTest.of_canonical
#print axioms Ruler170.Gram.Digits.cast_remainder
#print axioms Ruler170.Gram.Digits.digit_succ
#print axioms Ruler170.Gram.Digits.recover
#print axioms Ruler170.Gram.Digits.read_remainder
#print axioms Ruler170.Gram.Digits.Comparisons.reading
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_canonical
