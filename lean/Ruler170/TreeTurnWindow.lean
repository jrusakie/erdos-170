module

public import Ruler170.TreeTurnOffer

/-!
# Windows on the 200-cell lattice

The cell index changes at its right endpoint, except at 1. This is
essential for the objective at 1/10. Each of the two source windows
is bounded above by its largest value on the closed cell.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel

def Gate.tax (e : Gate) (j : ℕ) : ℤ :=
  (if j < 5*e.k then (e.u:ℤ) else 0) +
  (if j < 200-5*e.k then 0 else (e.v:ℤ))

def stepValue (G : List Gate) (j : ℕ) : ℤ :=
  (if j < 20 then (den:ℤ) else 0) - (G.map (fun e ↦ e.tax j)).sum

noncomputable section

def tick (j : ℕ) := (j:ℝ)/200

structure CellAt (x : ℝ) (j : ℕ) : Prop where
  bound : j < 200
  range : x ∈ Icc (tick j) (tick (j+1))
  seam : x = 1 ∨ x < tick (j+1)

theorem covered {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : ∃ j, CellAt x j := by
  rcases h.2.eq_or_lt with rfl|u
  · exact ⟨199,by decide,by norm_num [tick],Or.inl rfl⟩
  let j := ⌊200*x⌋₊
  have a : (j:ℝ) ≤ 200*x := Nat.floor_le (by linarith only [h.1])
  have b : 200*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have s : j < 200 := by exact_mod_cast (show (j:ℝ) < 200 by linarith only [a,u])
  have t : x < tick (j+1) := by unfold tick; push_cast; linarith only [b]
  exact ⟨j,s,⟨by unfold tick; linarith only [a],t.le⟩,Or.inr t⟩

theorem tick_step (j : ℕ) : tick (j+1) - tick j = 1/200 := by
  unfold tick
  push_cast
  ring

variable {x : ℝ} {j : ℕ}

theorem CellAt.objective (h : CellAt x j) :
    (((if j < 20 then (den:ℤ) else 0):ℤ):ℝ) = (den:ℝ)*(left 0.1).val x := by
  have lo : (j:ℝ)/200 ≤ x := h.range.1
  have p : 0 ≤ x := le_trans (by positivity) lo
  have eq : x < 0.1 ↔ j < 20 := by
    constructor
    · intro a; exact_mod_cast (show (j:ℝ) < 20 by linarith only [lo,a])
    intro a
    have d : ((j+1:ℕ):ℝ) ≤ 20 := by exact_mod_cast (show j+1 ≤ 20 by omega)
    have z : tick (j+1) ≤ 0.1 := by unfold tick; linarith only [d]
    rcases h.seam with e|e
    · linarith only [e,h.range.2,z]
    exact e.trans_le z
  simp only [left,window,Set.indicator,mem_Ico,p,true_and,eq]
  split <;> simp

theorem Gate.major (e : Gate) (h : CellAt x j) : e.value x ≤ (e.tax j:ℝ) := by
  have lo : (j:ℝ)/200 ≤ x := h.range.1
  have hi : x ≤ ((j+1:ℕ):ℝ)/200 := h.range.2
  have l : x < Even.cut e.k → j < 5*e.k := by
    unfold Even.cut
    intro v
    exact_mod_cast (show (j:ℝ) < 5*(e.k:ℝ) by linarith only [lo,v])
  have r : 1-Even.cut e.k < x → ¬ j < 200-5*e.k := by
    unfold Even.cut
    intro v
    have u : 200 < (j+1:ℕ)+5*e.k := by
      exact_mod_cast (show (200:ℝ) < ((j+1:ℕ):ℝ)+5*(e.k:ℝ) by linarith only [v,hi])
    omega
  unfold value tax
  rw [Int.cast_add]
  apply add_le_add
  · simp only [left,window,Set.indicator,mem_Ico]
    split
    · rename_i v
      rw [ite_eq_left (l v.2),mul_one,Int.cast_natCast]
    rw [mul_zero]
    split <;> simp
  simp only [right,window,Set.indicator,mem_Ioc]
  split
  · rename_i v
    rw [ite_eq_right (r v.1),mul_one,Int.cast_natCast]
  rw [mul_zero]
  split <;> simp

theorem ports_major (G : List Gate) (h : CellAt x j) :
    ports G x ≤ (((G.map (fun e ↦ e.tax j)).sum:ℤ):ℝ) := by
  induction G with
  | nil => simp [ports]
  | cons g gs ih =>
    simp only [ports,List.map_cons,List.sum_cons,Int.cast_add]
    exact add_le_add (g.major h) ih

theorem step_bound (G : List Gate) (h : CellAt x j) :
    (stepValue G j:ℝ) ≤ (den:ℝ)*(left 0.1).val x - ports G x := by
  rw [stepValue,Int.cast_sub,h.objective]
  exact sub_le_sub le_rfl (ports_major G h)

end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#print axioms covered
#print axioms CellAt.objective
#print axioms Gate.major
#print axioms step_bound
