module

public import Ruler170.LanesMask

/-!
# Reading a product including the high and low parts
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

def product (n x y k : ℕ) :=
  ∑ i ∈ range n, digit x i * (if i ≤ k then digit y (k-i) else 0)

variable {n m x y : ℕ}

theorem single (y i k m : ℕ) (b : y < R^m) :
    (∑ j ∈ range m, if i+j=k then digit y j else 0) =
      if i ≤ k then digit y (k-i) else 0 := by
  by_cases a : i ≤ k
  · have h (j : ℕ) : i+j=k ↔ j=k-i := by omega
    simp_rw [h]
    rw [sum_ite_eq',ite_eq_left a]
    split
    · rfl
    next t =>
      simp only [mem_range] at t
      exact (zero b (by omega)).symm
  rw [ite_eq_right a]
  exact sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

theorem product_eq (a : x < R^n) (b : y < R^m) :
    pack (n+m) (product n x y) = x*y := by
  have E (k : ℕ) : product n x y k =
      ∑ i ∈ range n, ∑ j ∈ range m, if i+j=k then digit x i * digit y j else 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← single y i k m b,mul_sum]
    simp only [mul_ite,mul_zero]
  unfold pack
  simp_rw [E,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [← exact_pack a,← exact_pack b]
  conv_rhs =>
    unfold pack
    rw [sum_mul]
    simp only [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have V : i+j ∈ range (n+m) := mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj))
  rw [sum_ite_eq,ite_eq_left V,pow_add]
  ring

theorem product_bound {s t : ℕ} (a : ∀ i < n, digit x i < s) (b : ∀ i, digit y i < t)
    (k : ℕ) : product n x y k ≤ n*(s*t) := by
  calc
    _ ≤ ∑ _ ∈ range n, s*t := by
      refine sum_le_sum fun i hi ↦ Nat.mul_le_mul (a _ (mem_range.mp hi)).le ?_
      split
      · exact (b _).le
      · exact Nat.zero_le _
    _ = _ := by simp

theorem digit_mul {s t k : ℕ} (a : x < R^n) (b : y < R^m)
    (c : ∀ i < n, digit x i < s) (d : ∀ i, digit y i < t)
    (e : n*(s*t) < R) (u : k < n+m) :
    digit (x*y) k = product n x y k := by
  conv_lhs => rw [← product_eq a b]
  exact take (fun i _ ↦ lt_of_le_of_lt (product_bound c d i) e) u

end Ruler170.Lanes
#print axioms Ruler170.Lanes.digit_mul
