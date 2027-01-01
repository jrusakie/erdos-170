module

public import Ruler170.GramCanonical

/-!
# One mask for all off-diagonal digits of a Gram row

This extends the mask of LanesMask to variable bit widths. The bounds
on the true signed coefficients still come from GramRange. In particular
a mask on the observed digits is never used to rule out carries.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits

variable {B m w t : ℕ}

/-- Two digits in [0,B) have a signed difference of absolute value below B.
Recovering the residue is therefore enough to recover every input digit. -/
theorem digit_packNat {f : ℕ → ℕ} (p : 0 < B) (size : ∀ i < m, f i < B)
    {d : ℕ} (hd : d < m) : digit B (packNat B m f) d = f d := by
  let X := packNat B m f
  have congr : pack B m (fun i ↦ (digit B X i : ℤ)) ≡
      pack B m (fun i ↦ (f i : ℤ)) [ZMOD (B : ℤ)^m] := by
    rw [← cast_packNat,← cast_packNat,recover,Int.natCast_mod,Nat.cast_pow]
    exact Int.mod_modEq _ _
  have small (i : ℕ) (hi : i < m) : |(f i : ℤ) - (digit B X i : ℤ)| < (B : ℤ) := by
    have a := size i hi
    have b : digit B X i < B := Nat.mod_lt _ p
    rw [abs_lt]
    omega
  have h := congr.dvd
  rw [← pack_sub] at h
  have e := zero_of_dvd (by exact_mod_cast p : 0 < (B : ℤ)) small h d hd
  exact Int.natCast_inj.mp (sub_eq_zero.mp e).symm

def ones (B m : ℕ) : ℕ := (B^m-1)/(B-1)
def mask (B m t : ℕ) : ℕ := (2^t-1) * ones B m

theorem ones_mul (large : 1 < B) (m : ℕ) :
    packNat B m (fun _ ↦ 1) * (B-1) + 1 = B^m := by
  unfold packNat
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,one_mul,add_mul,pow_succ]
    have a : B^m*(B-1)+B^m = B^m*B := by
      rw [← mul_add_one,Nat.sub_add_cancel large.le]
    omega

theorem ones_eq (large : 1 < B) (m : ℕ) : ones B m = packNat B m (fun _ ↦ 1) := by
  rw [ones,← ones_mul large m,Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt large)]

theorem mask_eq (large : 1 < B) (m t : ℕ) :
    mask B m t = packNat B m (fun _ ↦ 2^t-1) := by
  rw [mask,ones_eq large]
  simp only [packNat,mul_sum,one_mul]

theorem mask_lt (large : 1 < B) (fits : 2^t ≤ B) (m : ℕ) :
    mask B m t < B^m := by
  rw [mask,ones_eq large]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right fits 1)) ?_
  rw [mul_comm,← ones_mul large m]
  exact Nat.lt_succ_self _

theorem mask_digit (large : 1 < B) (fits : 2^t ≤ B) {d : ℕ} (hd : d < m) :
    digit B (mask B m t) d = 2^t-1 := by
  have a : 0 < (2:ℕ)^t := by positivity
  rw [mask_eq large]
  exact digit_packNat (by omega) (fun _ _ ↦ by omega) hd

theorem digit_and (w X Y d : ℕ) :
    digit (2^w) (X &&& Y) d = (digit (2^w) X d &&& digit (2^w) Y d) := by
  simp only [digit,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem masked_bound {X : ℕ} (large : 1 < (2:ℕ)^w) (fits : 2^t ≤ (2:ℕ)^w)
    (test : (X &&& mask (2^w) m t) = X) :
    X < (2^w)^m ∧ ∀ d < m, digit (2^w) X d < 2^t := by
  constructor
  · have h := Nat.and_le_right (n := X) (m := mask (2^w) m t)
    rw [test] at h
    exact h.trans_lt (mask_lt large fits m)
  intro d hd
  have h := Nat.and_le_right (n := digit (2^w) X d) (m := digit (2^w) (mask (2^w) m t) d)
  rw [← digit_and,test,mask_digit large fits hd] at h
  have p : 0 < (2:ℕ)^t := by positivity
  omega

/-- At the last cell there is no off-diagonal digit. -/
theorem last_mask (p : 0 < B) (A D t : ℕ) :
    (remainder B 1 A D / B &&& mask B 0 t) = remainder B 1 A D / B := by
  have h : remainder B 1 A D < B := by simpa only [pow_one] using remainder_lt p 1 A D
  rw [Nat.div_eq_of_lt h,Nat.zero_and]

theorem Comparisons.of_mask {n X : ℕ} {b c : ℤ}
    (large : 1 < (2:ℕ)^w) (fits : 2^t ≤ (2:ℕ)^w) (budget : (2:ℤ)^t ≤ 2*c)
    (diag : 1416*b + 1416*c ≤ ((X % 2^w : ℕ) : ℤ))
    (half : 2 * (X % 2^w) < 2^w)
    (test : (X / 2^w &&& mask (2^w) (n-1) t) = X / 2^w) :
    Comparisons (2^w) n X b c := by
  refine ⟨diag,half,?_⟩
  intro d hd
  have h := (masked_bound large fits test).2 d hd
  exact lt_of_lt_of_le (by exact_mod_cast h) budget

end Ruler170.Gram.Digits

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

theorem UpperTest.of_masks {M : Form} {H L : Cell → Cell → ℤ} {w t : ℕ} {b c : ℤ}
    (width : 72 ≤ w) (cap : c ≤ 2^32) (budget : (2:ℤ)^t ≤ 2*c)
    (hH : ∀ i j, i ≤ j → |H i j| ≤ 2^70) (hL : ∀ i k, |L i k| ≤ 2^28)
    (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ (b : ℝ))
    (rows : ∀ i : Cell, ∃ A D : ℕ,
      let B := (2:ℕ)^w
      let n := 1416-i.val
      let X := remainder B n A D
      ((A : ℤ) - (D : ℤ)) ≡ pack B n (fun d ↦ residualRow H L i d + c) [ZMOD (B : ℤ)^n] ∧
      1416*b + 1416*c ≤ ((X % B : ℕ) : ℤ) ∧ 2 * (X % B) < B ∧
      (X / B &&& mask B (n-1) t) = X / B) :
    UpperTest M := by
  have base : (2:ℕ)^72 ≤ 2^w := Nat.pow_le_pow_right (by decide) width
  have large : 1 < (2:ℕ)^w := lt_of_lt_of_le (by norm_num) base
  have fits : (2:ℕ)^t ≤ 2^w := by
    have a : (2:ℤ)^t ≤ 2^72 := by linarith only [cap,budget]
    exact le_trans (by exact_mod_cast a) base
  have pos : 0 ≤ c := by linarith only [budget,show 0 < (2:ℤ)^t by positivity]
  apply UpperTest.of_canonical base ⟨pos,cap⟩ hH hL e
  intro i
  obtain ⟨A,D,model,diag,half,test⟩ := rows i
  exact ⟨A,D,model,Comparisons.of_mask large fits budget diag half test⟩

end Ruler170.Wirtinger.Trace

#check @Ruler170.Gram.Digits.digit_packNat
#check @Ruler170.Gram.Digits.mask_digit
#check @Ruler170.Gram.Digits.masked_bound
#check @Ruler170.Gram.Digits.last_mask
#check @Ruler170.Gram.Digits.Comparisons.of_mask
#check @Ruler170.Wirtinger.Trace.UpperTest.of_masks
#print axioms Ruler170.Gram.Digits.digit_packNat
#print axioms Ruler170.Gram.Digits.mask_digit
#print axioms Ruler170.Gram.Digits.masked_bound
#print axioms Ruler170.Gram.Digits.last_mask
#print axioms Ruler170.Gram.Digits.Comparisons.of_mask
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_masks
