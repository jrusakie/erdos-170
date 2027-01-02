module

public import Ruler170.GramExtract

/-!
# Removing the bias from the natural Gram products of report 2-2

Read both partial sums over the columns used by the first row.
The signed factor in the second row can have an arbitrary tail.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits
open Ruler170.Spectral

/-- Only indices inside the square are used. -/
def factor (U : ℕ → ℕ → ℕ) (i k : Cell) : ℤ := (U i.val k.val : ℤ) - 2^28

def blockEntry (U : ℕ → ℕ → ℕ) (a r k : ℕ) : ℕ := U r (8*a+k)

def blockSum (U : ℕ → ℕ → ℕ) (K r : ℕ) : ℕ :=
  ∑ a ∈ range K, ∑ k ∈ range 8, blockEntry U a r k

def blockDot (U : ℕ → ℕ → ℕ) (K r s : ℕ) : ℕ :=
  ∑ a ∈ range K, ∑ k ∈ range 8, blockEntry U a r k * blockEntry U a s k

variable {U : ℕ → ℕ → ℕ} {M K : ℕ} {i : Cell}

theorem factor_bound (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (i k : Cell) : |factor U i k| ≤ 2^28 := by
  have h := size i.val i.isLt k.val k.isLt
  rw [factor,abs_le]
  omega

/-- Only L i k must vanish at and beyond M. -/
theorem product_prefix (width : M ≤ 1416)
    (tail : ∀ k : Cell, M ≤ k.val → factor U i k = 0) (j : Cell) :
    product (factor U) i j =
      ∑ k ∈ range M, ((U i.val k : ℤ) - 2^28) * ((U j.val k : ℤ) - 2^28) := by
  unfold product factor
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ((U i.val k : ℤ) - 2^28) * ((U j.val k : ℤ) - 2^28)) 1416]
  symm
  apply sum_subset (range_mono width)
  intro k hk hn
  have h := tail ⟨k,mem_range.mp hk⟩ (Nat.le_of_not_gt (fun lt ↦ hn (mem_range.mpr lt)))
  change (U i.val k : ℤ) - 2^28 = 0 at h
  rw [h,zero_mul]

theorem remove_bias (g : ℤ) (M : ℕ) (u v : ℕ → ℕ) :
    (∑ k ∈ range M, ((u k : ℤ) - g) * ((v k : ℤ) - g)) =
      ((∑ k ∈ range M, u k * v k : ℕ) : ℤ) -
      g * (((∑ k ∈ range M, u k : ℕ) : ℤ) + ((∑ k ∈ range M, v k : ℕ) : ℤ)) +
      (M : ℤ)*g^2 := by
  have e (k : ℕ) : ((u k : ℤ) - g) * ((v k : ℤ) - g) =
      ((u k * v k : ℕ) : ℤ) - g * ((u k : ℤ) + (v k : ℤ)) + g^2 := by
    rw [Nat.cast_mul]
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_sum]

/-- Group the prefix as in Refinement.blocks, with the block length on the left. -/
theorem blocks8 (K : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range (8*K), f k = ∑ a ∈ range K, ∑ k ∈ range 8, f (8*a+k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    conv_rhs => rw [sum_range_succ]
    rw [Nat.mul_succ,sum_range_add,ih]

theorem product_blocks (width : 8*K ≤ 1416)
    (tail : ∀ k : Cell, 8*K ≤ k.val → factor U i k = 0) (j : Cell) :
    product (factor U) i j =
      (blockDot U K i.val j.val : ℤ) -
      2^28 * ((blockSum U K i.val : ℤ) + (blockSum U K j.val : ℤ)) +
      ((8*K : ℕ) : ℤ) * ((2:ℤ)^28)^2 := by
  rw [product_prefix width tail j,remove_bias]
  simp only [blocks8,blockDot,blockSum,blockEntry]

/-- The suffix of the packed accumulator starting on the diagonal. -/
def suffixRow (U : ℕ → ℕ → ℕ) (K : ℕ) (i : Cell) (F : ℕ → ℕ → ℕ) : ℕ :=
  extractRow 72 8 (1416-i.val)
    (accumulate (2^72) K 8 (8*1416) F (fun a ↦ reverseBlock 8 (blockEntry U a)) /
      (2^576)^i.val)

theorem suffixRow_eq (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (i : Cell) {F : ℕ → ℕ → ℕ}
    (hf : ∀ a < K, ∀ k < 8, F a k < 2^29) :
    suffixRow U K i F = packNat (2^576) (1416-i.val)
      (fun d ↦ ∑ a ∈ range K, ∑ k ∈ range 8, F a k * blockEntry U a (i.val+d) k) := by
  refine extract_inner8_from (V := blockEntry U) (m := 1416) (by omega) hf ?_ (by omega)
  intro a ha r hr k hk
  exact size r hr (8*a+k) (by omega)

theorem dotRow_eq (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (i : Cell) :
    suffixRow U K i (fun a k ↦ blockEntry U a i.val k) =
      packNat (2^576) (1416-i.val) (fun d ↦ blockDot U K i.val (i.val+d)) := by
  apply suffixRow_eq size width i
  intro a ha k hk
  exact size i.val i.isLt (8*a+k) (by omega)

/-- A single accumulator with unit weights gives the second partial
sum at every column, using the same K as for the first row. -/
theorem sumsRow_eq (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (i : Cell) :
    suffixRow U K i (fun _ _ ↦ 1) =
      packNat (2^576) (1416-i.val) (fun d ↦ blockSum U K (i.val+d)) := by
  rw [suffixRow_eq size width i (fun _ _ _ _ ↦ by norm_num)]
  simp only [one_mul,blockSum]

end Ruler170.Gram.Digits

#check @Ruler170.Gram.Digits.factor_bound
#check @Ruler170.Gram.Digits.product_prefix
#check @Ruler170.Gram.Digits.product_blocks
#check @Ruler170.Gram.Digits.dotRow_eq
#check @Ruler170.Gram.Digits.sumsRow_eq
#print axioms Ruler170.Gram.Digits.factor_bound
#print axioms Ruler170.Gram.Digits.product_prefix
#print axioms Ruler170.Gram.Digits.remove_bias
#print axioms Ruler170.Gram.Digits.product_blocks
#print axioms Ruler170.Gram.Digits.dotRow_eq
#print axioms Ruler170.Gram.Digits.sumsRow_eq
