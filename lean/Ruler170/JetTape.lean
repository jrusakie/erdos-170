module

public import Ruler170.JetDigits

/-!
# Aggregation at equal knots in the integer representation
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

abbrev Letter := ℕ × ℤ
abbrev Tape := List Letter
def letter (p : Pulse) : Letter := (p.1,pack p.2)
def tape (u : Train) : Tape := u.map letter
def weight (u : Train) := (u.map fun p ↦ sumAbs p.2).sum

theorem weight_cons (p : Pulse) (u : Train) : weight (p::u) = sumAbs p.2 + weight u := by
  simp [weight]

theorem weight_pos (u : Train) : 0 ≤ weight u := by
  induction u with
  | nil => exact le_rfl
  | cons p u ih => rw [weight_cons]; exact add_nonneg (sumAbs_pos _) ih

theorem weight_add (u v : Train) : weight (u++v) = weight u + weight v := by
  simp [weight]

theorem zero_all {u : Train} (w : weight u < radix)
    (h : (tape u).all (fun p ↦ p.2 == 0) = true) (x : ℝ) : read u x = 0 := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [weight_cons] at w
    change (letter p :: tape u).all _ = true at h
    rw [List.all_cons,Bool.and_eq_true] at h
    have H := sumAbs_pos p.2
    have T := weight_pos u
    have J : pack p.2 = 0 := eq_of_beq h.1
    rw [read_cons,ih (by omega) h.2,add_zero,atom,E,pack_zero p.2 (by omega) J,ite_self]

def put (p : Letter) : Tape → Tape
  | [] => [p]
  | q::u => if p.1 < q.1 then p::q::u else
    if p.1 = q.1 then (p.1,p.2+q.2)::u else q :: put p u

def fold : Tape → Tape
  | [] => []
  | p::u => put p (fold u)

theorem tape_insert (p : Pulse) (u : Train) : tape (insert p u) = put (letter p) (tape u) := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    change tape (insert p (q::u)) = put (letter p) (letter q::tape u)
    rw [insert,put]
    by_cases h : p.1 < q.1
    · simp [letter,h,tape]
    by_cases e : p.1 = q.1
    · simp [letter,e,tape,pack_add]
    simp only [letter,h,e,↓reduceIte]
    exact congrArg (List.cons (letter q)) ih

theorem tape_gather (u : Train) : tape (gather u) = fold (tape u) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    change tape (gather (p::u)) = fold (letter p::tape u)
    rw [gather,fold,tape_insert,ih]

theorem weight_insert (p : Pulse) (u : Train) : weight (insert p u) ≤ sumAbs p.2 + weight u := by
  induction u with
  | nil => exact (weight_cons p []).le
  | cons q u ih =>
    rw [insert,weight_cons]
    split
    · rw [weight_cons,weight_cons]
    split
    · rw [weight_cons,← add_assoc]
      exact add_le_add_left (sumAbs_add _ _) _
    rw [weight_cons,add_left_comm (sumAbs p.2)]
    exact add_le_add_right ih _

theorem weight_gather (u : Train) : weight (gather u) ≤ weight u := by
  induction u with
  | nil => exact le_rfl
  | cons p u ih =>
    rw [gather,weight_cons]
    exact (weight_insert _ _).trans (add_le_add_right ih _)

end

end Ruler170.Jets
#print axioms Ruler170.Jets.weight_gather
