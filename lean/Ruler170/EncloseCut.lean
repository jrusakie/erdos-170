module

public import Ruler170.EncloseValues

/-!
# Verified clipping in the physical coordinate

Both sides use closed enclosures. An empty intersection is detected
before division. A single shared endpoint is retained.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

def image (u : Panel) (l r : ℕ) : Box :=
  let loc (n : ℕ) := unit * (2*(n:ℤ)-(u.l+u.r:ℤ))
  (Box.mk (loc l) (loc r)).shrink ((u.r:ℤ)-u.l)

def inspect (u : Panel) (l r : ℕ) (z : List ℤ) (d : ℤ) (y : Box) (n : ℕ) :=
  let a := max l u.l
  let b := min r u.r
  if b < a then true else run z d y n (image u a b)

theorem maps {u : Panel} {x : ℝ} (p : u.valid = true) {l r : ℕ}
    (a : x ∈ Icc (edge l) (edge r)) :
    (image u l r).Holds ((unit:ℝ)*arg u x) := by
  have P : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast valid u p)
  have L := (div_le_iff₀ base_pos).mp a.1
  have R := (le_div_iff₀ base_pos).mp a.2
  rw [arg,← mul_div_assoc]
  have C : 0 < (((u.r:ℤ)-u.l:ℤ):ℝ) := by push_cast; exact P
  rw [← Int.cast_natCast u.r,← Int.cast_natCast u.l,← Int.cast_sub]
  apply Box.outward _ C
  simp only [Box.Holds,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  constructor <;> apply mul_le_mul_of_nonneg_left _ unit_pos.le <;> linarith only [L,R]

theorem inspect_ok {u : Panel} {x : ℝ} (p : u.valid = true) {l r : ℕ} (a : x ∈ hull u)
    (b : x ∈ Icc (edge l) (edge r)) {z : List ℤ} {d : ℤ} {y : Box} {n : ℕ}
    (pos : 0 < (d:ℝ)) (H : inspect u l r z d y n = true) :
    y.Holds ((million:ℝ)*(eval z (arg u x)/d)) := by
  have L : edge (max l u.l) ≤ x := by
    rcases le_total l u.l with t|t
    · rw [max_eq_right t]
      exact a.1
    rw [max_eq_left t]
    exact b.1
  have R : x ≤ edge (min r u.r) := by
    rcases le_total r u.r with t|t
    · rw [min_eq_left t]
      exact b.2
    rw [min_eq_right t]
    exact a.2
  have e := edge_le.mp (L.trans R)
  rw [inspect] at H
  rw [ite_eq_right e.not_gt] at H
  exact sound pos (maps p ⟨L,R⟩) H

end Ruler170.Enclose
#print axioms Ruler170.Enclose.inspect_ok
