module

public import Ruler170.GramMask

/-!
# Accumulating products before reading a block

Use the reversed blocks of report 2-2. The convolution proof adapts
LanesProduct to a variable radix and bounds all positions of the sum
before extracting any one of them.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits

def convolution (q m : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range q, ∑ d ∈ range m, if i+d=k then f i * g d else 0

def accumulate (β K q m : ℕ) (F G : ℕ → ℕ → ℕ) : ℕ :=
  ∑ a ∈ range K, packNat β q (F a) * packNat β m (G a)

theorem pack_convolution (β q m : ℕ) (f g : ℕ → ℕ) :
    packNat β (q+m) (convolution q m f g) = packNat β q f * packNat β m g := by
  unfold packNat
  conv_lhs => simp only [convolution,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs =>
    rw [sum_mul]
    simp only [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have h : i+d ∈ range (q+m) :=
    mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hd))
  rw [sum_ite_eq,ite_eq_left h,pow_add]
  ring

theorem pack_accumulate (β K q m : ℕ) (F G : ℕ → ℕ → ℕ) :
    packNat β (q+m) (fun k ↦ ∑ a ∈ range K, convolution q m (F a) (G a) k) =
      accumulate β K q m F G := by
  unfold accumulate
  simp_rw [← pack_convolution]
  unfold packNat
  simp only [sum_mul]
  rw [sum_comm]

private theorem at_index (i k m : ℕ) (v : ℕ → ℕ) :
    (∑ d ∈ range m, if i+d=k then v d else 0) =
      if i ≤ k ∧ k-i < m then v (k-i) else 0 := by
  by_cases a : i ≤ k
  · have h (d : ℕ) : i+d=k ↔ d=k-i := by omega
    simp_rw [h]
    rw [sum_ite_eq']
    simp only [mem_range,a,true_and]
  rw [ite_eq_right (by omega : ¬(i ≤ k ∧ k-i < m))]
  exact sum_eq_zero fun d _ ↦ ite_eq_right (by omega)

variable {β K q m s j n : ℕ} {F G : ℕ → ℕ → ℕ}

theorem convolution_bound {f g : ℕ → ℕ} (hf : ∀ i < q, f i < s)
    (hg : ∀ d < m, g d < s) (k : ℕ) :
    convolution q m f g k ≤ q * s^2 := by
  calc
    _ ≤ ∑ _ ∈ range q, s*s := by
      unfold convolution
      refine sum_le_sum fun i hi ↦ ?_
      rw [at_index i k m (fun d ↦ f i * g d)]
      split
      · next h => exact Nat.mul_le_mul (hf i (mem_range.mp hi)).le (hg _ h.2).le
      · exact Nat.zero_le _
    _ = _ := by simp [pow_two]

theorem digit_accumulate (hf : ∀ a < K, ∀ i < q, F a i < s)
    (hg : ∀ a < K, ∀ d < m, G a d < s) (cap : K*q*s^2 < β)
    {k : ℕ} (hk : k < q+m) :
    digit β (accumulate β K q m F G) k =
      ∑ a ∈ range K, convolution q m (F a) (G a) k := by
  rw [← pack_accumulate]
  refine digit_packNat (lt_of_le_of_lt (Nat.zero_le _) cap) ?_ hk
  intro d _
  refine lt_of_le_of_lt ?_ cap
  calc
    _ ≤ ∑ _ ∈ range K, q*s^2 := sum_le_sum fun a ha ↦
      convolution_bound (hf a (mem_range.mp ha)) (hg a (mem_range.mp ha)) d
    _ = _ := by simp [mul_assoc]

/-- At the last digit of a complete group, all q matching positions
belong to that group, including when its last position is m-1. -/
theorem digit_group (hf : ∀ a < K, ∀ i < q, F a i < s)
    (hg : ∀ a < K, ∀ d < m, G a d < s) (cap : K*q*s^2 < β)
    (hq : 0 < q) (hj : q*(j+1) ≤ m) :
    digit β (accumulate β K q m F G) (q*j+q-1) =
      ∑ a ∈ range K, ∑ i ∈ range q, F a i * G a (q*j + (q-1-i)) := by
  rw [Nat.mul_succ] at hj
  rw [digit_accumulate hf hg cap (by omega : q*j+q-1 < q+m)]
  refine sum_congr rfl fun a _ ↦ ?_
  unfold convolution
  refine sum_congr rfl fun i hi ↦ ?_
  have h := mem_range.mp hi
  rw [at_index i (q*j+q-1) m (fun d ↦ F a i * G a d),
    ite_eq_left (by omega : i ≤ q*j+q-1 ∧ q*j+q-1-i < m),
    show q*j+q-1-i = q*j+(q-1-i) by omega]

/-- V takes a row and a column within one block. Reverse the columns
of each row, keeping the rows in their original order. -/
def reverseBlock (q : ℕ) (V : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  V (d/q) (q-1-d%q)

theorem reverseBlock_at (V : ℕ → ℕ → ℕ) (j : ℕ) {i : ℕ} (hi : i < q) :
    reverseBlock q V (q*j+(q-1-i)) = V j i := by
  have p : 0 < q := by omega
  have l : q-1-i < q := by omega
  rw [reverseBlock,add_comm (q*j),Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt l,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,show q-1-(q-1-i) = i by omega]

variable {V : ℕ → ℕ → ℕ → ℕ}

theorem digit_inner (hf : ∀ a < K, ∀ i < q, F a i < s)
    (hv : ∀ a < K, ∀ d < m, reverseBlock q (V a) d < s) (cap : K*q*s^2 < β)
    (hq : 0 < q) (hj : q*(j+1) ≤ m) :
    digit β (accumulate β K q m F (fun a ↦ reverseBlock q (V a))) (q*j+q-1) =
      ∑ a ∈ range K, ∑ i ∈ range q, F a i * V a j i := by
  rw [digit_group hf hv cap hq hj]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun i hi ↦ ?_
  rw [reverseBlock_at _ _ (mem_range.mp hi)]

theorem digit_inner8 (hk : K ≤ 177) (hf : ∀ a < K, ∀ i < 8, F a i < 2^29)
    (hv : ∀ a < K, ∀ r < n, ∀ i < 8, V a r i < 2^29) (hj : j < n) :
    digit (2^72) (accumulate (2^72) K 8 (8*n) F (fun a ↦ reverseBlock 8 (V a))) (8*j+7) =
      ∑ a ∈ range K, ∑ i ∈ range 8, F a i * V a j i := by
  have cap : K*8*((2:ℕ)^29)^2 < 2^72 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 8 hk)) (by norm_num)
  rw [show 8*j+7 = 8*j+8-1 by omega]
  apply digit_inner hf _ cap (by decide) (by omega)
  intro a ha d hd
  exact hv a ha (d/8) (by omega) (8-1-d%8) (by omega)

/-- Three products of 5 by 5 each fit on their own. Their sum
carries into the next position, although its raw coefficient is zero. -/
theorem separate_insufficient :
    2 * (6:ℕ)^2 < 73 ∧
    digit 73 (accumulate 73 3 2 2 (fun _ i ↦ if i=0 then 5 else 0)
      (fun _ d ↦ if d=0 then 5 else 0)) 1 = 1 ∧
    (∑ _ ∈ range 3, convolution 2 2 (fun i ↦ if i=0 then 5 else 0)
      (fun d ↦ if d=0 then 5 else 0) 1) = 0 := by
  norm_num [digit,accumulate,packNat,convolution,sum_range_succ]

end Ruler170.Gram.Digits

#check @Ruler170.Gram.Digits.digit_accumulate
#check @Ruler170.Gram.Digits.digit_group
#check @Ruler170.Gram.Digits.digit_inner
#check @Ruler170.Gram.Digits.digit_inner8
#print axioms Ruler170.Gram.Digits.pack_convolution
#print axioms Ruler170.Gram.Digits.digit_accumulate
#print axioms Ruler170.Gram.Digits.digit_group
#print axioms Ruler170.Gram.Digits.digit_inner
#print axioms Ruler170.Gram.Digits.digit_inner8
#print axioms Ruler170.Gram.Digits.separate_insufficient
