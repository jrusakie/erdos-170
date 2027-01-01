module

public import Ruler170.LanesTotal

/-!
# Batch checking and exhaustive row and column index sets
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

abbrev Vec := List (ℕ × ℕ)

def atIndex (v : Vec) (i : ℕ) := (v[i]?).getD (0,0)
def sums (v : Vec) := (v.map (fun x ↦ x.1+x.2)).sum

def Data.batch (d : Data) : ℕ → Vec → Bool
  | _,[] => true
  | i,x::v => d.check i x.1 x.2 && d.batch (i+1) v

def cols (v : Vec) :=
  let w := sums v
  (List.range 400).all (fun i ↦ Nat.ble (digit w i*100000) (163849*S))

theorem sums_eq (v : Vec) :
    sums v = ∑ i ∈ range v.length, ((atIndex v i).1+(atIndex v i).2) := by
  induction v with
  | nil => simp [sums]
  | cons a v ih =>
    rw [List.length_cons,sum_range_succ']
    change a.1+a.2+sums v = _
    rw [ih,add_comm]
    rfl

theorem merge (d : Data) (i : ℕ) (u v : Vec) :
    d.batch i (u ++ v) = (d.batch i u && d.batch (i+u.length) v) := by
  induction u generalizing i with
  | nil => simp [Data.batch]
  | cons a u ih =>
    rw [List.cons_append,Data.batch,Data.batch,ih,List.length_cons,Bool.and_assoc,
      show i+1+u.length = i+(u.length+1) by omega]

theorem lookup {d : Data} {k : ℕ} {u : Vec} (a : d.batch k u = true)
    (j : ℕ) (h : j < u.length) :
    d.check (k+j) (atIndex u j).1 (atIndex u j).2 = true := by
  induction u generalizing k j with
  | nil => simp at h
  | cons x u ih =>
    rw [Data.batch,Bool.and_eq_true] at a
    cases j with
    | zero => exact a.1
    | succ j =>
      rw [show k+(j+1) = k+1+j by omega]
      exact ih a.2 j (by simpa using h)

structure Certified (d : Data) (u : Vec) : Prop where
  valid : d.valid = true
  length : u.length = 400
  scan : d.batch 0 u = true
  columns : cols u = true

namespace Certified
variable {d : Data} {u : Vec} (A : Certified d u)
include A

theorem row (i : ℕ) (p : i < 400) :
    d.check i (atIndex u i).1 (atIndex u i).2 = true := by
  have E := lookup A.scan i (by rwa [A.length])
  rwa [zero_add] at E

theorem row_sum (i : ℕ) (p : i < 400) :
    (∑ j ∈ range 400, part (atIndex u i).1 (atIndex u i).2 j)*100000 ≤ 276899*S := by
  obtain ⟨a,b,c,_⟩ := Data.parse (A.row i p)
  rwa [← sum_row a b]

theorem col_sum (j : ℕ) (p : j < 400) :
    (∑ i ∈ range 400, part (atIndex u i).1 (atIndex u i).2 j)*100000 ≤ 163849*S := by
  have E := A.columns
  simp only [cols,List.all_eq_true,List.mem_range] at E
  have C := Nat.le_of_ble_eq_true (E j p)
  have a : ∀ i < 400, power (atIndex u i).1 400 :=
    fun i hi ↦ (Data.parse (A.row i hi)).1
  have b : ∀ i < 400, power (atIndex u i).2 400 :=
    fun i hi ↦ (Data.parse (A.row i hi)).2.1
  rwa [sums_eq,A.length,sum_column a b p] at C

end Certified

end Ruler170.Lanes
#print axioms Ruler170.Lanes.Certified.col_sum
