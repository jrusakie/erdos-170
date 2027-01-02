module

public import Ruler170.LanesArithmetic

/-!
# Matrix entries and the two orientations of a row product
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

def S : ℕ := 2^40
def K : ℕ := 2^48
def cap : ℕ := S*S + 400*(S*S) + 400*(S*S)
def power (x n : ℕ) := x < R^n ∧ ∀ i, digit x i < S

theorem ok_power {n x : ℕ} (a : ok n 40 x = true) : power x n := by
  have H := checked a (by decide +kernel)
  refine ⟨H.1,fun i ↦ ?_⟩
  rcases lt_or_ge i n with e|e
  · exact H.2 i e
  rw [zero H.1 e]
  decide +kernel

structure Data where
  z : ℕ
  p : ℕ
  q : ℕ

namespace Data

variable (d : Data)

def valid := Nat.ble d.z S && ok 799 40 d.p && ok 400 40 d.q
def digitM (i j : ℕ) :=
  digit d.p (i+j) + if i ≤ j then digit d.q (j-i) else 0
def row (i : ℕ) := ((d.p >>> (96*i)) + (d.q <<< (96*i))) % R^400
def act (v : ℕ) :=
  (d.z*v + v*d.q + ((readRev v * d.p) >>> (96*399))) % R^400
def action (x j : ℕ) := d.z*digit x j + ∑ i ∈ range 400, digit x i * d.digitM i j

variable {d} (h : d.valid = true)
include h

theorem good : d.z ≤ S ∧ power d.p 799 ∧ power d.q 400 := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1,ok_power h.1.2,ok_power h.2⟩

theorem read_row (i : ℕ) : Reads (d.row i) (d.digitM i) (S+S) := by
  have E := good h
  refine Reads.cut (Reads.add (f:=fun j ↦ digit d.p (i+j))
    (g:=fun j ↦ if i ≤ j then digit d.q (j-i) else 0) ?_ ?_ (by decide +kernel))
  · intro j _
    rw [drop]
    exact ⟨rfl,(E.2.1.2 _).le⟩
  intro j _
  rw [right]
  refine ⟨rfl,?_⟩
  dsimp only
  split
  · exact (E.2.2.2 _).le
  · exact Nat.zero_le _

theorem triangular {x : ℕ} (a : power x 400) :
    Reads (x*d.q) (product 400 x d.q) (400*(S*S)) := by
  have e := (good h).2.2
  have s (i : ℕ) (_ : i < 400) := a.2 i
  exact fun j hj ↦ ⟨digit_mul a.1 e.1 s e.2 (by decide +kernel) (by omega),
    product_bound s e.2 j⟩

theorem reflected {x : ℕ} (a : power x 400) :
    Reads ((readRev x * d.p) >>> (96*399))
      (fun j ↦ ∑ i ∈ range 400, digit x i * digit d.p (i+j)) (400*(S*S)) := by
  have e := (good h).2.1
  obtain ⟨p,q⟩ := row_reverse a.1
  have s (i : ℕ) (u : i < 400) : digit (readRev x) i < S := by rw [q i u]; exact a.2 _
  intro j hj
  rw [drop,digit_mul p e.1 s e.2 (by decide +kernel) (by omega)]
  have l := product_bound s e.2 (399+j)
  suffices v : product 400 (readRev x) d.p (399+j) =
      ∑ i ∈ range 400, digit x i * digit d.p (i+j) from ⟨v,v.ge.trans l⟩
  rw [product,← sum_range_reflect (fun i ↦ digit x i * digit d.p (i+j)) 400]
  refine sum_congr rfl fun i hi ↦ ?_
  have u := mem_range.mp hi
  rw [q i u,ite_eq_left (show i ≤ 399+j by omega)]
  congr 2
  omega

end Data

end Ruler170.Lanes
#print axioms Ruler170.Lanes.Data.reflected
