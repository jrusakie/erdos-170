module

public import Ruler170.GramBlock

/-!
# Extracting the last digit of every complete block at once

The masking identity holds for any natural input, even with nonzero
digits beyond the requested window. The application to report 2-2
uses the carry bound proved in GramBlock before applying the mask.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits

def extractRow (t q n Z : ℕ) : ℕ :=
  (Z / (2^t)^(q-1)) &&& mask ((2^t)^q) n t

variable {t q i j n m K : ℕ}

private theorem widths (ht : 0 < t) (hq : 0 < q) :
    1 < ((2:ℕ)^t)^q ∧ (2:ℕ)^t ≤ (2^t)^q := by
  have a : 2 ≤ (2:ℕ)^t := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ t from ht)
  have b : (2:ℕ)^t ≤ (2^t)^q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)^t) (show 1 ≤ q from hq)
  exact ⟨lt_of_lt_of_le (by omega) b,b⟩

theorem extract_digit (ht : 0 < t) (hq : 0 < q) (Z : ℕ) (hj : j < n) :
    digit ((2^t)^q) (extractRow t q n Z) j = digit (2^t) Z (q*j+q-1) := by
  obtain ⟨large,fits⟩ := widths ht hq
  have div : (2:ℕ)^t ∣ (2^t)^q := dvd_pow_self _ hq.ne'
  have e := digit_and (t*q) (Z / (2^t)^(q-1)) (mask ((2^t)^q) n t) j
  rw [pow_mul 2 t q] at e
  rw [extractRow,e,mask_digit large fits hj,Nat.and_two_pow_sub_one_eq_mod,
    digit,Nat.mod_mod_of_dvd _ div,Nat.div_div_eq_div_mul,
    ← pow_mul ((2:ℕ)^t) q j,← pow_add,show q-1+q*j = q*j+q-1 by omega]
  rfl

/-- The mask also discards all groups at indices ≥ n. -/
theorem extractRow_eq (ht : 0 < t) (hq : 0 < q) (n Z : ℕ) :
    extractRow t q n Z = packNat ((2^t)^q) n (fun j ↦ digit (2^t) Z (q*j+q-1)) := by
  obtain ⟨large,fits⟩ := widths ht hq
  have small : extractRow t q n Z < ((2^t)^q)^n :=
    lt_of_le_of_lt Nat.and_le_right (mask_lt large fits n)
  calc
    _ = packNat ((2^t)^q) n (digit ((2^t)^q) (extractRow t q n Z)) := by
      rw [recover,Nat.mod_eq_of_lt small]
    _ = _ := by
      unfold packNat
      refine sum_congr rfl fun j hj ↦ ?_
      rw [extract_digit ht hq Z (mem_range.mp hj)]

theorem digit_drop_groups (β q i d Z : ℕ) :
    digit β (Z / (β^q)^i) d = digit β Z (q*i+d) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,← pow_mul β q i,← pow_add]

variable {F : ℕ → ℕ → ℕ} {V : ℕ → ℕ → ℕ → ℕ}

/-- A window of n consecutive inner products, starting at i. Taking
n = m-i recovers the upper triangle from the diagonal onward. -/
theorem extract_inner8_from (hk : K ≤ 177) (hf : ∀ a < K, ∀ k < 8, F a k < 2^29)
    (hv : ∀ a < K, ∀ r < m, ∀ k < 8, V a r k < 2^29) (window : i+n ≤ m) :
    extractRow 72 8 n
      (accumulate (2^72) K 8 (8*m) F (fun a ↦ reverseBlock 8 (V a)) / (2^576)^i) =
    packNat (2^576) n (fun j ↦ ∑ a ∈ range K, ∑ k ∈ range 8, F a k * V a (i+j) k) := by
  have radix : ((2:ℕ)^72)^8 = 2^576 := by rw [← pow_mul]
  rw [← radix,extractRow_eq (by decide : 0 < 72) (by decide : 0 < 8)]
  unfold packNat
  refine sum_congr rfl fun j hj ↦ ?_
  have h := mem_range.mp hj
  dsimp only
  rw [digit_drop_groups,show 8*i+(8*j+8-1) = 8*(i+j)+7 by omega,
    digit_inner8 hk hf hv (by omega : i+j < m)]

theorem extract_inner8 (hk : K ≤ 177) (hf : ∀ a < K, ∀ k < 8, F a k < 2^29)
    (hv : ∀ a < K, ∀ r < n, ∀ k < 8, V a r k < 2^29) :
    extractRow 72 8 n (accumulate (2^72) K 8 (8*n) F (fun a ↦ reverseBlock 8 (V a))) =
    packNat (2^576) n (fun j ↦ ∑ a ∈ range K, ∑ k ∈ range 8, F a k * V a j k) := by
  simpa only [pow_zero,Nat.div_one,zero_add] using
    extract_inner8_from hk hf hv (by omega : 0+n ≤ n)

end Ruler170.Gram.Digits

#check @Ruler170.Gram.Digits.extract_digit
#check @Ruler170.Gram.Digits.extractRow_eq
#check @Ruler170.Gram.Digits.extract_inner8_from
#check @Ruler170.Gram.Digits.extract_inner8
#print axioms Ruler170.Gram.Digits.extract_digit
#print axioms Ruler170.Gram.Digits.extractRow_eq
#print axioms Ruler170.Gram.Digits.digit_drop_groups
#print axioms Ruler170.Gram.Digits.extract_inner8_from
#print axioms Ruler170.Gram.Digits.extract_inner8
