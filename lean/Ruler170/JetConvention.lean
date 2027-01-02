module

public import Ruler170.JetSegment

/-!
# Agreement at every point for evaluation and almost everywhere for integration
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def Regular (r : Bool) (x : ℝ) : Prop := ∀ n : ℕ, point r x ≠ edge n

theorem ae_regular (r : Bool) : ∀ᵐ x ∂volume, Regular r x := by
  refine ae_all_iff.mpr fun n ↦ ?_
  cases r
  · exact volume.ae_ne (edge n)
  filter_upwards [volume.ae_ne (1-edge n)] with x hx
  simp only [point,ite_true]
  exact fun e ↦ hx (by linarith only [e])

theorem closed (u : Panel) (x : ℝ) (p : x ≤ 1) :
    hit false true u x ↔ point false x ∈ domain u := by
  by_cases h : u.r = B
  · simp [hit,index,point,domain,h,hull,edge_end,p]
  simp [hit,index,point,domain,h]

theorem grid_free {u : Panel} (a : u.valid = true) (b : u.r ≤ B) (r : Bool) {x : ℝ}
    (e : Regular r x) :
    hit r false u x ↔ point r x ∈ domain u := by
  have E : point r x ∈ domain u ↔ edge u.l < point r x ∧ point r x < edge u.r := by
    have L := e u.l
    have R := e u.r
    rw [domain]
    split
    · exact and_congr ⟨fun h ↦ lt_of_le_of_ne h L.symm,le_of_lt⟩
        ⟨fun h ↦ lt_of_le_of_ne h R,le_of_lt⟩
    exact and_congr_left' ⟨fun h ↦ lt_of_le_of_ne h L.symm,le_of_lt⟩
  rw [E]
  cases r
  · simp only [hit,index,point,Bool.false_eq_true,ite_true,ite_false,false_and,false_or]
    exact and_congr_left' ⟨fun h ↦ lt_of_le_of_ne h (e u.l).symm,le_of_lt⟩
  simp only [hit,index,point,Bool.false_eq_true,ite_true,ite_false,false_and,false_or]
  rw [edge_sub b,edge_sub ((Enclose.valid u a).le.trans b),edge_end]
  have R : 1-x ≠ edge u.r := e u.r
  constructor
  · intro H
    exact ⟨by linarith only [H.2],lt_of_le_of_ne (by linarith only [H.1]) R⟩
  intro H
  exact ⟨by linarith only [H.2],by linarith only [H.1]⟩

end

end Ruler170.Jets
#print axioms Ruler170.Jets.grid_free
