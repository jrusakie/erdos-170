module

public import Ruler170.JetTape

/-!
# Multiplication and filtering before coefficient extraction
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def combine (p q : Letter) : Letter := (p.1+q.1,radix*p.2*q.2)
def cross (u v : Tape) := u.flatMap (fun p ↦ v.map (combine p))
def slide (i : ℕ) (u : Tape) : Tape := u.map fun p ↦ (i+p.1,p.2)
def trim (i : ℕ) (u : Tape) : Tape := u.filter fun p ↦ decide (p.1 ≤ i)

theorem tape_add (u v : Train) : tape (u++v) = tape u ++ tape v := List.map_append

theorem tape_map (p : Pulse) (v : Train) :
    tape (v.map (join p)) = (tape v).map (combine (letter p)) := by
  simp [tape,letter,Function.comp_def,combine,join,pack_times]

theorem tape_mix (u v : Train) : tape (mix u v) = cross (tape u) (tape v) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    change tape (v.map (join p) ++ mix u v) =
      (tape v).map (combine (letter p)) ++ cross (tape u) (tape v)
    rw [tape_add,tape_map,ih]

theorem weight_map (p : Pulse) (v : Train) : weight (v.map (join p)) ≤ sumAbs p.2 * weight v := by
  induction v with
  | nil => simp [weight]
  | cons q v ih =>
    rw [List.map_cons,weight_cons,weight_cons,mul_add]
    exact add_le_add (sumAbs_times _ _) ih

theorem weight_mix (u v : Train) : weight (mix u v) ≤ weight u * weight v := by
  induction u with
  | nil => simp [mix,weight]
  | cons p u ih =>
    change weight (v.map (join p) ++ mix u v) ≤ _
    rw [weight_add,weight_cons,add_mul]
    exact add_le_add (weight_map _ _) ih

theorem tape_shift (i : ℕ) (u : Train) : tape (shift i u) = slide i (tape u) := by
  simp [tape,letter,Function.comp_def,slide,shift]

theorem weight_shift (i : ℕ) (u : Train) : weight (shift i u) = weight u := by
  simp [weight,Function.comp_def,shift]

theorem tape_crop (i : ℕ) (u : Train) : tape (crop i u) = trim i (tape u) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    change tape ((p::u).filter (fun z : Pulse ↦ decide (z.1 ≤ i))) =
      (letter p :: tape u).filter (fun z ↦ decide (z.1 ≤ i))
    rw [List.filter_cons,List.filter_cons]
    by_cases h : p.1 ≤ i
    · simp [letter,h]
      exact congrArg (List.cons (letter p)) ih
    simp [letter,h]
    exact ih

theorem weight_crop (i : ℕ) (u : Train) : weight (crop i u) ≤ weight u := by
  induction u with
  | nil => exact le_rfl
  | cons p u ih =>
    change weight ((p::u).filter (fun z ↦ decide (z.1 ≤ i))) ≤ _
    rw [List.filter_cons,weight_cons]
    split
    · rw [weight_cons]; exact add_le_add_right ih _
    exact ih.trans (le_add_of_nonneg_left (sumAbs_pos _))

end

end Ruler170.Jets
#print axioms Ruler170.Jets.weight_crop
