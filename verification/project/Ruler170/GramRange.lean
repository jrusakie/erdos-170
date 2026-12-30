module

public import Ruler170.GramDigits

/-!
# A priori bounds for decoding the upper Gram residuals

The range of the signed coefficients follows from H and L before
reading any digits. Only digit zero needs a separate half-radix test.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits
open Ruler170.Spectral

variable {H L : Cell → Cell → ℤ} {B b c : ℤ}

theorem product_bound (hL : ∀ i k, |L i k| ≤ 2^28) (i j : Cell) :
    |product L i j| ≤ 1416 * (2:ℤ)^56 := by
  unfold product
  calc
    _ ≤ ∑ k, |L i k * L j k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Cell, (2:ℤ)^56 := by
      refine sum_le_sum fun k _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_mul (hL i k) (hL j k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    _ = _ := by simp [Cell]

theorem shifted_size (base : 2^72 ≤ B) (shift : 0 ≤ c ∧ c ≤ 2^32)
    (hH : ∀ i j, i ≤ j → |H i j| ≤ 2^70) (hL : ∀ i k, |L i k| ≤ 2^28)
    {i j : Cell} (ij : i ≤ j) :
    2 * |H i j - product L i j + c| < B := by
  have u : |H i j - product L i j + c| ≤ 2^70 + 1416 * 2^56 + 2^32 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg shift.1]
    exact add_le_add ((abs_sub ..).trans (add_le_add (hH i j ij) (product_bound hL i j))) shift.2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left u (by norm_num))
    (lt_of_lt_of_le (by norm_num) base)

theorem row_size (base : 2^72 ≤ B) (shift : 0 ≤ c ∧ c ≤ 2^32)
    (hH : ∀ i j, i ≤ j → |H i j| ≤ 2^70) (hL : ∀ i k, |L i k| ≤ 2^28)
    (i : Cell) : ∀ d < 1416-i.val, 2 * |residualRow H L i d + c| < B := by
  intro d hd
  have h : i.val + d < 1416 := by omega
  rw [residualRow,dite_eq_left h]
  exact shifted_size base shift hH hL (i := i) (j := ⟨i.val+d,h⟩) (Nat.le_add_right _ _)

theorem tail_half (base : 2^72 ≤ B) (shift : c ≤ 2^32) {x : ℤ} (h : x < 2*c) :
    2*x < B := by
  linarith only [base,shift,h]

/-- A and D are natural encodings. Their difference and its remainder
are taken in the integers, and the proposed digits are nonnegative. -/
structure Reading (B b c : ℤ) (n : ℕ) (r : ℕ → ℤ) (A D : ℕ) (x : ℕ → ℕ) : Prop where
  model : ((A : ℤ) - (D : ℤ)) ≡ pack B n (fun d ↦ r d + c) [ZMOD B^n]
  read : pack B n (fun d ↦ (x d : ℤ)) = ((A : ℤ) - (D : ℤ)) % B^n
  diagonal : 1416*b + 1416*c ≤ (x 0 : ℤ)
  half : 2 * (x 0 : ℤ) < B
  rest : ∀ d, 0 < d → d < n → (x d : ℤ) < 2*c

theorem Reading.row (base : 2^72 ≤ B) (shift : 0 ≤ c ∧ c ≤ 2^32)
    (hH : ∀ i j, i ≤ j → |H i j| ≤ 2^70) (hL : ∀ i k, |L i k| ≤ 2^28)
    {i : Cell} {A D : ℕ} {x : ℕ → ℕ}
    (h : Reading B b c (1416-i.val) (residualRow H L i) A D x) :
    Row B b c (1416-i.val) (residualRow H L i) (fun d ↦ (x d : ℤ)) := by
  refine ⟨row_size base shift hH hL i,?_,congr_of_difference h.model h.read,
    h.diagonal,h.rest⟩
  intro d hd
  refine ⟨Int.natCast_nonneg _,?_⟩
  rcases Nat.eq_zero_or_pos d with e|pos
  · subst d
    exact h.half
  exact tail_half base shift.2 (h.rest d pos hd)

end Ruler170.Gram.Digits

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

theorem UpperTest.of_readings {M : Form} {H L : Cell → Cell → ℤ} {B b c : ℤ}
    (base : 2^72 ≤ B) (shift : 0 ≤ c ∧ c ≤ 2^32)
    (hH : ∀ i j, i ≤ j → |H i j| ≤ 2^70) (hL : ∀ i k, |L i k| ≤ 2^28)
    (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ (b : ℝ))
    (reads : ∀ i : Cell, ∃ A D x, Reading B b c (1416-i.val) (residualRow H L i) A D x) :
    UpperTest M := by
  have p : 0 < B := lt_of_lt_of_le (by norm_num) base
  apply UpperTest.of_rows (L := L) (c := c) p e
  intro i
  obtain ⟨A,D,x,h⟩ := reads i
  exact ⟨_,h.row base shift hH hL⟩

end Ruler170.Wirtinger.Trace

#check @Ruler170.Gram.Digits.product_bound
#check @Ruler170.Gram.Digits.shifted_size
#check @Ruler170.Gram.Digits.row_size
#check @Ruler170.Gram.Digits.tail_half
#print Ruler170.Gram.Digits.Reading
#check @Ruler170.Gram.Digits.Reading.row
#check @Ruler170.Wirtinger.Trace.UpperTest.of_readings
#print axioms Ruler170.Gram.Digits.product_bound
#print axioms Ruler170.Gram.Digits.shifted_size
#print axioms Ruler170.Gram.Digits.row_size
#print axioms Ruler170.Gram.Digits.tail_half
#print axioms Ruler170.Gram.Digits.Reading.row
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_readings
