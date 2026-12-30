module

public import Ruler170.PriceWall

/-! El control de cada celda da una cota real incluso en los nudos de ambas cajas. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section

variable {g : List Wall} {a d : Pulse} {x : ℝ} {u : Train} {w : Wall}

theorem estimate (h : scan g a u d = true) (m : w ∈ g)
    (e : x ∈ Icc (edge (tick w.lo)) (edge (tick w.hi)))
    (l : edge a.1 ≤ x) (r : x < edge d.1) (f : x ≤ 2) :
    |E a.2 (x-edge a.1) + read u x| ≤ (w.limit:ℝ) + u.length * 1e60 := by
  induction u generalizing a with
  | nil =>
    rw [scan,beq_iff_eq] at h
    subst a
    exact (r.not_ge l).elim
  | cons p u ih =>
    rw [scan,Bool.and_eq_true] at h
    obtain ⟨i,_,k,_⟩ := cell_ok h.1
    rw [read_cons,atom,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases q : edge p.1 ≤ x
    · rw [ite_eq_left q]
      have K := ih h.2 q
      change |E (add (move (p.1-a.1) a.2) p.2) (x-edge p.1) + read u x| ≤ _ at K
      rw [E_add] at K
      have W := (advance (p := a.2) i ⟨q,f⟩).trans (Caps.finite _ k)
      rw [abs_le] at W K ⊢
      constructor <;> linarith only [W.1,W.2,K.1,K.2]
    have M := lt_of_not_ge q
    rw [ite_eq_right q,before h.2 M,zero_add,add_zero]
    apply (inside h.1 m e l M).trans
    have L : (0:ℝ) ≤ u.length := by positivity
    linarith only [L]

def Verified (U : Track) (g : List Wall) :=
  ∀ w ∈ g, ∀ x ∈ Icc (edge (tick w.lo)) (edge (tick w.hi)),
    |read U.seq x / (10:ℝ)^180| + 4e-12 ≤ w.top/100

theorem verify {U : Track} {n : ℕ} (a : (U.cut (tick n)).test u = true)
    (h : scan g Caps.origin u d = true) (k : u.length ≤ 1000)
    (b : tick n < d.1) (c : d.1 ≤ stop) (z : ∀ w ∈ g, w.hi ≤ n) : Verified U g := by
  intro w m x e
  have y := e.2.trans (edge_le.mpr (Nat.mul_le_mul_right _ (z w m)))
  have l : edge Caps.origin.1 ≤ x := (edge_le.mpr (Nat.zero_le _)).trans e.1
  have r : x < edge d.1 := y.trans_lt (edge_lt.mpr b)
  have f : x ≤ 2 := r.le.trans ((edge_le.mpr c).trans_eq end_value)
  have E₀ : E Caps.origin.2 (x-edge Caps.origin.1) = 0 := rfl
  have H := estimate h m e l r f
  rw [E₀,zero_add,Wall.limit] at H
  have A : read U.seq x = read u x := by
    rw [← read_crop (u := U.seq) y]
    exact (U.cut (tick n)).agree _ a x
  have j : (u.length:ℝ) ≤ 1000 := by exact_mod_cast k
  rw [A,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^180)]
  push_cast at H
  linarith only [H,j]

def mulT (u v : Train) := (Track.start u).times (Track.start v)
def autoT := mulT pNeg pPos
def tailT := mulT yPos pPos
def crossT := (mulT yNeg pPos).plus (tailT.right B)

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @estimate
#check @verify
#print axioms estimate
#print axioms verify
