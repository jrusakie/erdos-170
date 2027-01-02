module

public import Ruler170.GramShift

/-!
# Signed row model for the upper Gram test

The inputs are natural numbers. The two sides of the residual are
assembled separately, and subtraction is performed in the integers.
No upper bound on the two encodings of H is required.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits
open Ruler170.Spectral

def rowBase : ℕ := 2^576
theorem rowBase_floor : 2^40 ≤ rowBase := by decide +kernel
theorem rowBase_large : 1 < rowBase := lt_of_lt_of_le (by norm_num) rowBase_floor

def upperRow (H : Cell → Cell → ℤ) (i : Cell) (d : ℕ) : ℤ :=
  if h : i.val+d < 1416 then H i ⟨i.val+d,h⟩ else 0

def sumsRow (U : ℕ → ℕ → ℕ) (K : ℕ) (i : Cell) : ℕ :=
  suffixRow U K i (fun _ _ ↦ 1)

def dotRow (U : ℕ → ℕ → ℕ) (K : ℕ) (i : Cell) : ℕ :=
  suffixRow U K i (fun a k ↦ blockEntry U a i.val k)

def rowPlus (n c S : ℕ) : ℕ :=
  (2^28 * (S % rowBase) + c) * ones rowBase n + 2^28 * S

def rowMinus (n K T : ℕ) : ℕ :=
  T + (8*K)*(2^28)^2 * ones rowBase n

variable {U : ℕ → ℕ → ℕ} {K : ℕ} {i : Cell} {H : Cell → Cell → ℤ}

theorem blockSum_lt (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) {r : ℕ} (hr : r < 1416) :
    blockSum U K r < rowBase := by
  calc
    _ = ∑ k ∈ range (8*K), U r k := (blocks8 K (U r)).symm
    _ ≤ ∑ _ ∈ range (8*K), (2:ℕ)^29 :=
      sum_le_sum fun k hk ↦ (size r hr k ((mem_range.mp hk).trans_le width)).le
    _ = 8*K*2^29 := by simp
    _ ≤ 1416*2^29 := Nat.mul_le_mul_right _ width
    _ < 2^40 := by norm_num
    _ ≤ rowBase := rowBase_floor

theorem sumsRow_pack (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (i : Cell) :
    sumsRow U K i = packNat rowBase (1416-i.val) (fun d ↦ blockSum U K (i.val+d)) :=
  sumsRow_eq size width i

theorem dotRow_pack (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (i : Cell) :
    dotRow U K i = packNat rowBase (1416-i.val) (fun d ↦ blockDot U K i.val (i.val+d)) :=
  dotRow_eq size width i

/-- The suffix always includes its diagonal, including at the last cell. -/
theorem sumsRow_first (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (i : Cell) :
    sumsRow U K i % rowBase = blockSum U K i.val := by
  rw [sumsRow_pack size width]
  have h := digit_packNat (m := 1416-i.val) (f := fun d ↦ blockSum U K (i.val+d))
    (Nat.zero_lt_of_lt rowBase_large) (fun d hd ↦ blockSum_lt size width (by omega))
    (show 0 < 1416-i.val by omega)
  simpa only [digit,pow_zero,Nat.div_one,Nat.add_zero] using h

/-- The correction is an exact identity of signed sums, before reduction. -/
theorem residual_pack (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (tail : ∀ k : Cell, 8*K ≤ k.val → factor U i k = 0)
    (H : Cell → Cell → ℤ) (c : ℕ) :
    pack rowBase (1416-i.val) (fun d ↦ residualRow H (factor U) i d + (c : ℤ)) =
      pack rowBase (1416-i.val) (upperRow H i) +
        ((rowPlus (1416-i.val) c (sumsRow U K i) : ℤ) -
          (rowMinus (1416-i.val) K (dotRow U K i) : ℤ)) := by
  rw [rowPlus,rowMinus,sumsRow_first size width,sumsRow_pack size width,
    dotRow_pack size width,ones_eq rowBase_large]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    cast_packNat,pack,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  have valid : i.val+d < 1416 := by
    have := mem_range.mp hd
    omega
  simp only [residualRow,upperRow,dite_eq_left valid,product_blocks width tail]
  push_cast
  ring

theorem row_model (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (width : 8*K ≤ 1416) (tail : ∀ k : Cell, 8*K ≤ k.val → factor U i k = 0)
    {P Q : ℕ} (input : ((P : ℤ) - (Q : ℤ)) ≡
      pack rowBase (1416-i.val) (upperRow H i) [ZMOD (rowBase : ℤ)^(1416-i.val)])
    (c : ℕ) :
    (((P + rowPlus (1416-i.val) c (sumsRow U K i) : ℕ) : ℤ) -
      ((Q + rowMinus (1416-i.val) K (dotRow U K i) : ℕ) : ℤ)) ≡
        pack rowBase (1416-i.val) (fun d ↦ residualRow H (factor U) i d + (c : ℤ))
          [ZMOD (rowBase : ℤ)^(1416-i.val)] := by
  rw [residual_pack size width tail,Nat.cast_add P,Nat.cast_add Q,add_sub_add_comm]
  exact input.add_right _

end Ruler170.Gram.Digits

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

/-- The only row congruence left to supply is for H alone. -/
theorem UpperTest.of_model {M : Form} {H : Cell → Cell → ℤ} {U : ℕ → ℕ → ℕ}
    {b : ℤ} {c t : ℕ}
    (cap : c ≤ 2^32) (budget : (2:ℤ)^t ≤ 2*(c : ℤ))
    (hH : ∀ i j, i ≤ j → |H i j| ≤ 2^70) (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ (b : ℝ))
    (rows : ∀ i : Cell, ∃ K P Q : ℕ,
      let n := 1416-i.val
      let A := P + rowPlus n c (sumsRow U K i)
      let D := Q + rowMinus n K (dotRow U K i)
      let X := remainder rowBase n A D
      8*K ≤ 1416 ∧ (∀ k : Cell, 8*K ≤ k.val → factor U i k = 0) ∧
      ((P : ℤ) - (Q : ℤ)) ≡ pack rowBase n (upperRow H i) [ZMOD (rowBase : ℤ)^n] ∧
      1416*b + 1416*(c : ℤ) ≤ ((X % rowBase : ℕ) : ℤ) ∧ 2 * (X % rowBase) < rowBase ∧
      (X / rowBase &&& mask rowBase (n-1) t) = X / rowBase) :
    UpperTest M := by
  apply UpperTest.of_masks (w := 576) (by decide) (by exact_mod_cast cap) budget
    hH (factor_bound size) e
  intro i
  obtain ⟨K,P,Q,width,tail,input,diag,half,test⟩ := rows i
  exact ⟨P + rowPlus _ c (sumsRow U K i), Q + rowMinus _ K (dotRow U K i),
    row_model size width tail input c,diag,half,test⟩

end Ruler170.Wirtinger.Trace

#check @Ruler170.Gram.Digits.sumsRow_first
#check @Ruler170.Gram.Digits.residual_pack
#check @Ruler170.Gram.Digits.row_model
#check @Ruler170.Wirtinger.Trace.UpperTest.of_model
#print axioms Ruler170.Gram.Digits.blockSum_lt
#print axioms Ruler170.Gram.Digits.sumsRow_first
#print axioms Ruler170.Gram.Digits.residual_pack
#print axioms Ruler170.Gram.Digits.row_model
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_model
