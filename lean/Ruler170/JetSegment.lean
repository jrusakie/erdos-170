module

public import Ruler170.JetRay

/-!
# Error of the difference of the two activations of a panel
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

theorem segment_eq (f : Data) (u : Panel) (r last : Bool) (x : ℝ) :
    read (segment f r last u) x = atom (pulse f u r true) x -
      if last = true ∧ u.r = B then 0 else atom (pulse f u r false) x := by
  simp only [segment,Bool.and_eq_true,beq_iff_eq]
  split
  · rw [read_cons,read_nil,sub_zero,add_zero]
  rw [read_cons,read_cons,read_nil,add_zero]
  simp only [atom,E_mul,Int.cast_neg,Int.cast_one,neg_mul,one_mul]
  by_cases a : edge (pulse f u r false).1 ≤ x <;> simp [a,sub_eq_add_neg]

theorem index_le (u : Panel) (a : u.valid = true) (r : Bool) :
    edge (index r true u) ≤ edge (index r false u) := by
  have E := (Enclose.valid u a).le
  rw [edge_le]
  cases r
  · exact E
  · exact Nat.sub_le_sub_left E B

theorem atom_zero {f : Data} {u : Panel} {r front : Bool} {x : ℝ}
    (l : x < edge (index r front u)) : atom (pulse f u r front) x = 0 := by
  rw [atom]
  exact ite_eq_right l.not_ge

theorem segment_bound {f : Data} {u : Panel} (v : f.valid = true)
    (a : u.valid = true) (b : u.r ≤ B) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : hit r last u x ↔ point r x ∈ domain u) :
    |read (segment f r last u) x - (domain u).indicator
      (fun z ↦ (S:ℝ)*(height u z / f.scale)) (point r x)| ≤ 2e17 := by
  rw [segment_eq]
  have J := index_le u a r
  rcases lt_or_ge x (edge (index r true u)) with L|L
  · have E : point r x ∉ domain u := fun h ↦ L.not_ge (e.mpr h).1
    rw [indicator_of_notMem E,atom_zero L,atom_zero (L.trans_le J)]
    split <;> norm_num
  have A := endpoint_bound v a b r true p L
  by_cases t : last = true ∧ u.r = B
  · rw [ite_eq_left t,sub_zero,indicator_of_mem (e.mp ⟨L,Or.inl t⟩)]
    exact A.trans (by norm_num)
  rw [ite_eq_right t]
  rcases lt_or_ge x (edge (index r false u)) with R|R
  · rw [atom_zero R,sub_zero,indicator_of_mem (e.mp ⟨L,Or.inr R⟩)]
    exact A.trans (by norm_num)
  have E : point r x ∉ domain u := fun h ↦ R.not_gt ((e.mpr h).2.resolve_left t)
  rw [indicator_of_notMem E,sub_zero]
  have C := endpoint_bound v a b r false p R
  exact (abs_sub_le _ (target f u r x) _).trans (by
    rw [abs_sub_comm (target f u r x)]
    exact (add_le_add A C).trans (by norm_num))

end

end Ruler170.Jets
#print axioms Ruler170.Jets.segment_bound
