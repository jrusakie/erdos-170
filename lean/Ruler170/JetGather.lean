module

public import Ruler170.JetAlgebra

/-!
# Combining all impulses at a common knot before advancing
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

def insert (p : Pulse) : Train → Train
  | [] => [p]
  | q::u => if p.1 < q.1 then p::q::u else
    if p.1 = q.1 then (p.1,add p.2 q.2)::u else q :: insert p u

def gather : Train → Train
  | [] => []
  | p::u => insert p (gather u)

def crop (n : ℕ) (u : Train) : Train := u.filter (fun p ↦ decide (p.1 ≤ n))

theorem read_insert (p : Pulse) (u : Train) (x : ℝ) :
    read (insert p u) x = atom p x + read u x := by
  induction u with
  | nil => exact read_cons p [] x
  | cons q u ih =>
    rw [insert]
    split
    · exact read_cons p (q::u) x
    split
    · next a =>
      rw [read_cons,read_cons,← add_assoc,atom,atom,atom]
      simp only [a,E_add]
      split <;> simp
    rw [read_cons,read_cons,ih,add_left_comm]

theorem read_gather (u : Train) (x : ℝ) : read (gather u) x = read u x := by
  induction u with
  | nil => rfl
  | cons p u ih => rw [gather,read_insert,ih,read_cons]

theorem read_crop {n : ℕ} {x : ℝ} (h : x ≤ edge n) (u : Train) :
    read (crop n u) x = read u x := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    by_cases v : p.1 ≤ n
    · have a : crop n (p::u) = p::crop n u := by simp [crop,v]
      rw [a,read_cons,ih,read_cons]
    have a : crop n (p::u) = crop n u := by simp [crop,v]
    have l := lt_of_le_of_lt h (edge_lt.mpr (lt_of_not_ge v))
    rw [a,ih,read_cons,atom,ite_eq_right l.not_ge,zero_add]

end Ruler170.Jets
#print axioms Ruler170.Jets.read_gather
