module

public import Ruler170.LanesAction

/-!
# Row masses and the column accumulator
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

theorem congruence (n : ℕ) (f : ℕ → ℕ) :
    pack n f ≡ ∑ i ∈ range n, f i [MOD R-1] := by
  induction n with
  | zero => simp [pack,Nat.ModEq]
  | succ n ih =>
    rw [pack_next,sum_range_succ]
    have h : R ≡ 1 [MOD R-1] := by decide +kernel
    have e := (h.pow n).mul_left (f n)
    rw [one_pow,mul_one] at e
    exact ih.add e

def part (x y j : ℕ) := digit x j + digit y j

theorem packed_part {x y : ℕ} (a : power x 400) (b : power y 400) :
    x+y = pack 400 (part x y) := by
  unfold part pack
  simp only [add_mul,sum_add_distrib]
  exact congrArg₂ (·+·) (exact_pack a.1).symm (exact_pack b.1).symm

theorem sum_row {x y : ℕ} (a : power x 400) (b : power y 400) :
    (x+y) % (R-1) = ∑ i ∈ range 400, part x y i := by
  have E : ∑ i ∈ range 400, part x y i < R-1 := by
    calc
      _ ≤ ∑ _ ∈ range 400, (S+S) := sum_le_sum fun i _ ↦ Nat.add_le_add (a.2 i).le (b.2 i).le
      _ = 400*(S+S) := by rw [sum_const,card_range,smul_eq_mul]
      _ < _ := by decide +kernel
  rw [packed_part a b]
  exact Eq.trans (congruence 400 (part x y)) (Nat.mod_eq_of_lt E)

theorem sum_column {x y : ℕ → ℕ} (p : ∀ i < 400, power (x i) 400)
    (q : ∀ i < 400, power (y i) 400) {j : ℕ} (h : j < 400) :
    digit (∑ i ∈ range 400, (x i + y i)) j =
      ∑ i ∈ range 400, part (x i) (y i) j := by
  let f k := ∑ i ∈ range 400, part (x i) (y i) k
  have E (k : ℕ) (_ : k < 400) : f k < R := by
    calc
      _ ≤ ∑ _ ∈ range 400, (S+S) := sum_le_sum fun i hi ↦
        Nat.add_le_add ((p i (mem_range.mp hi)).2 k).le ((q i (mem_range.mp hi)).2 k).le
      _ = 400*(S+S) := by rw [sum_const,card_range,smul_eq_mul]
      _ < _ := by decide +kernel
  suffices c : ∑ i ∈ range 400, (x i + y i) = pack 400 f by rw [c]; exact take E h
  unfold pack f
  simp only [sum_mul]
  rw [sum_comm (s:=range 400) (t:=range 400) (f:=fun k i ↦ part (x i) (y i) k * R^k)]
  exact sum_congr rfl fun i hi ↦ packed_part (p i (mem_range.mp hi)) (q i (mem_range.mp hi))

end Ruler170.Lanes
#print axioms Ruler170.Lanes.sum_column
