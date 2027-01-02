module

public import Ruler170.LanesDistance

/-!
# Exhaustive intervals of node indices
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

def positive (i : ℕ) := 800*knot + (i+1)*(B-knot)
def negative (i : ℕ) := i*(B-knot)

def testP (d : Data) (i : ℕ) := hit (positive i) (digit d.p i)
def testQ (d : Data) (i : ℕ) := hit (negative i) (digit d.q i)

def interval (f : ℕ → Bool) (start count : ℕ) :=
  (List.range count).all (fun i ↦ f (start+i))

theorem interval_ok {f : ℕ → Bool} {a n : ℕ} (h : interval f a n = true) :
    ∀ i, a ≤ i → i < a+n → f i = true := by
  intro i l r
  have E := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le l] at E

structure Samples (d : Data) : Prop where
  fixed : |(S:ℝ)*a₀ - d.z| ≤ 1
  plus : ∀ i < 799, testP d i = true
  minus : ∀ i < 400, testQ d i = true

theorem pointP (i : ℕ) :
    location (positive i) = 2*b₀ + (i+1:ℝ)*H := by
  have P := base_pos
  rw [positive,location,H_eq,← knot_eq,edge,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_sub (show knot ≤ B by decide +kernel)]
  push_cast
  field_simp
  ring

theorem pointQ (i : ℕ) : location (negative i) = i*H := by
  rw [negative,location,H_eq,Nat.cast_mul,Nat.cast_sub (show knot ≤ B by decide +kernel)]
  ring

end Ruler170.Lanes
#print axioms Ruler170.Lanes.pointP
