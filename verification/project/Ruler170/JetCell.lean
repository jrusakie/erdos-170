module

public import Ruler170.JetInteger

/-!
# The closed-cell test and the total assigned to one translation
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def check (p : List ℤ) (h : ℕ) (u : ℤ) :=
  (List.range (p.length+1)).all (fun j ↦ decide (|coeffZ h p 0 p.length j| ≤ u))

theorem check_ok {p : List ℤ} {h : ℕ} {u : ℤ} {x : ℝ} (a : edge h ≤ 2)
    (w : check p h u = true) (b : x ∈ Icc (0:ℝ) (edge h)) :
    |E p x| ≤ (u:ℝ)+4^p.length := by
  apply enclosure p b
  intro j hj
  have H := of_decide_eq_true (List.all_eq_true.mp w j (List.mem_range.mpr (by omega)))
  have P : |(coeffZ h p 0 p.length j:ℝ)| ≤ u := by exact_mod_cast H
  have D := coeff_error a p 0 p.length j hj
  have R := abs_le.mp D
  have T := abs_le.mp P
  exact abs_le.mpr ⟨by linarith only [R.2,T.1],by linarith only [R.1,T.2]⟩

theorem edge_sub {u v : ℕ} (a : u ≤ v) : edge (v-u) = edge v - edge u := by
  rw [edge,Nat.cast_sub a,sub_div]
  rfl

theorem edge_pos (i : ℕ) : 0 ≤ edge i := by unfold edge; positivity

theorem advance {p : List ℤ} {x : ℝ} {a b : ℕ} (h : a ≤ b) (e : x ∈ Icc (edge b) 2) :
    |E (move (b-a) p) (x-edge b) - E p (x-edge a)| ≤ 8^p.length := by
  have N := edge_pos a
  have c : edge (b-a) ≤ 2 := by rw [edge_sub h]; linarith only [e.1,e.2,N]
  have V : x-edge b ∈ Icc (0:ℝ) 2 :=
    ⟨sub_nonneg.mpr e.1,(sub_le_self x (edge_pos b)).trans e.2⟩
  have Z := move_error c p V
  rwa [edge_sub h,sub_add_sub_cancel] at Z

end

end Ruler170.Jets
#print axioms Ruler170.Jets.check_ok
