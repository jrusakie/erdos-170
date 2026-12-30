module

public import Ruler170.TreeTurnNodes

/-!
# From three integer inequalities at the nodes to an entire leaf

At node j the primary row is checked with the windows of the cell
starting at j and the cell ending at j. The extra endpoint tests are
harmless. They allow all three arrays to have exactly 201 entries.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel Harmonic CosInt Ruler170.Branches.Trees.Even

def Gate.offset (e : Gate) (p j : ℕ) : ℤ :=
  (if j < 5*e.k+p then (e.u:ℤ) else 0) +
  (if j < 200-5*e.k+p then 0 else (e.v:ℤ))

def traceValue (G : List Gate) (p j : ℕ) : ℤ :=
  (if j < 20+p then (den:ℤ) else 0) - (G.map (fun e ↦ e.offset p j)).sum

theorem trace_cell (G : List Gate) (p j : ℕ) : traceValue G p (j+p) = stepValue G j := by
  simp only [traceValue,stepValue,Gate.offset,Gate.tax,add_lt_add_iff_right]

namespace Leaf

def floor₁ (L : Leaf) : ℤ :=
  S*L.l + chargeCost L.m + bendCost (K L.modes) + fee₁ L.modes

def floor₂ (L : Leaf) : ℤ := S*(L.r-L.m) + bendCost (J L.modes) + fee₂ L.modes

def front (L : Leaf) (p j : ℕ) : ℤ :=
  S*traceValue L.gates p j - L.floor₁ - sum₁ L.modes j

def back (L : Leaf) (j : ℕ) : ℤ := -L.floor₂ - sum₂ L.modes j

structure Grid (L : Leaf) : Prop where
  start : ∀ j < 201, 0 ≤ L.front 0 j
  finish : ∀ j < 201, 0 ≤ L.front 1 j
  other : ∀ j < 201, 0 ≤ L.back j

noncomputable section

variable {P : List Slice} {L : Leaf} (u : L.paid P = true) (g : L.Grid)
include u

theorem active : L.modes.all (Mode.check P) = true := by
  rw [paid,Bool.and_eq_true,Bool.and_eq_true] at u
  exact u.1.1

theorem primary_node {j p : ℕ} (a : j+p ≤ 200) (c : 0 ≤ L.front p (j+p)) :
    ((L.l:ℝ)+charge L.m-stepValue L.gates j) + slopeCost (K L.modes)*(1/200)^2/8 ≤
      -pulse L.modes (tick (j+p)) := by
  have t := (samples (active u) a).1
  rw [front,trace_cell,floor₁] at c
  have v := Int.cast_le (R := ℝ) |>.mpr c
  rw [Int.cast_zero,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add,
    Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_natCast,charge_cost,bend_cost] at v
  apply le_of_mul_le_mul_left _ pos
  linarith only [t,v]

include g

theorem secondary_node {j : ℕ} (h : j ≤ 200) :
    ((L.r:ℝ)-L.m) + slopeCost (J L.modes)*(1/200)^2/8 ≤ -echo L.modes (tick j) := by
  have t := (samples (active u) h).2
  have e := g.other j (by omega)
  rw [back,floor₂] at e
  have v := Int.cast_le (R := ℝ) |>.mpr e
  rw [Int.cast_zero,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_sub,Int.cast_natCast,bend_cost] at v
  apply le_of_mul_le_mul_left _ pos
  linarith only [t,v]

theorem primary_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (L.l:ℝ) ≤ (den:ℝ)*(left 0.1).val x - L.f x := by
  obtain ⟨j,h⟩ := covered hx
  have c := h.bound
  have t : (L.l:ℝ)+charge L.m-stepValue L.gates j ≤ -pulse L.modes x := by
    apply (pulse_bend (active u)).lower h.range
    · rw [tick_step]; exact primary_node (j := j) (p := 0) u (by omega) (g.start j (by omega))
    rw [tick_step]; exact primary_node (j := j) (p := 1) u c (g.finish (j+1) (by omega))
  unfold f
  linarith only [t,step_bound L.gates h]

theorem secondary_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (L.r:ℝ) ≤ -L.g x := by
  obtain ⟨j,h⟩ := covered hx
  have c := h.bound
  have t : (L.r:ℝ)-L.m ≤ -echo L.modes x := by
    apply (echo_bend L.modes).lower h.range
    · rw [tick_step]; exact secondary_node u g c.le
    rw [tick_step]; exact secondary_node u g c
  unfold Leaf.g
  linarith only [t]

theorem derive {p : Schedule} {Γ : Context} (s : Supply p)
    (known : ∀ d ∈ P, d.atom ∈ Γ ∧ d.belt ∈ Γ) :
    Derives p Γ [[leftHalf]] := by
  have t := Leaf.linear s known u (primary_bound u g) (secondary_bound u g)
  apply Derives.add (a := leftHalf) (.linear t)
  exact .finish List.mem_cons_self (by simp)

end
end Leaf
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @Leaf.derive
#print axioms Leaf.primary_bound
#print axioms Leaf.secondary_bound
#print axioms Leaf.derive
