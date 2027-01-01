module

public import Ruler170.TreePhaseSample

/-!
# A uniform grid certificate for a sum of cosines

The same rounding and interpolation allowance applies at every node.
The two grid endpoints and the case of zero grid steps are included.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Phases
open CosInt

def clears (L : Series) (N : ℕ) (l : ℤ) (j : ℕ) : Bool :=
  let D := 8*(N:ℤ)^2*(R:ℤ)^2
  decide ((S:ℤ)*(D*l + curv L) ≤ D*sumAt L N j)

def grid (L : Series) (N : ℕ) (l : ℤ) (a : ℕ) : ℕ → Bool
  | 0 => clears L N l a
  | n+1 => grid L N l a n && clears L N l (a+n+1)

noncomputable section

variable {L : Series} {N a n j : ℕ} {l : ℤ}

theorem clear_bound (h : 0 < N) (e : clears L N l j = true) :
    (l:ℝ) + ((curv L:ℝ)/(R:ℝ)^2)*(1/(N:ℝ))^2/8 ≤ eval L (node N j) := by
  have r := Rpos
  have s := pos
  have hn : (0:ℝ) < N := by exact_mod_cast h
  have d : 0 < 8*(N:ℝ)^2*(R:ℝ)^2 := by positivity
  have b : (S:ℝ)*(8*(N:ℝ)^2*(R:ℝ)^2*l + curv L) ≤
      8*(N:ℝ)^2*(R:ℝ)^2*sumAt L N j := by exact_mod_cast of_decide_eq_true e
  have w := b.trans (mul_le_mul_of_nonneg_left (sumAt_le L h j) d.le)
  apply (mul_le_mul_iff_right₀ (mul_pos s d)).mp
  rw [mul_assoc,mul_assoc]
  convert w using 1
  · field_simp
  ring

theorem cell (h : 0 < N) (u : clears L N l j = true) (v : clears L N l (j+1) = true)
    {x : ℝ} (hx : x ∈ Icc (node N j) (node N (j+1))) : (l:ℝ) ≤ eval L x := by
  have len : node N (j+1) - node N j = 1/(N:ℝ) := by
    unfold node
    push_cast
    ring
  apply (bend L).lower hx
  · rw [len]
    exact clear_bound h u
  rw [len]
  exact clear_bound h v

theorem grid_last (e : grid L N l a n = true) : clears L N l (a+n) = true := by
  cases n with
  | zero => exact e
  | succ n =>
    rw [grid,Bool.and_eq_true] at e
    exact e.2

def Bound (L : Series) (N : ℕ) (l : ℤ) (a b : ℕ) :=
  ∀ x ∈ Icc (node N a) (node N b), (l:ℝ) ≤ eval L x

theorem Bound.join {b c : ℕ} (u : Bound L N l a b) (v : Bound L N l b c) :
    Bound L N l a c := by
  intro x hx
  rcases le_total x (node N b) with h|h
  · exact u x ⟨hx.1,h⟩
  exact v x ⟨h,hx.2⟩

theorem grid_sound (h : 0 < N) (e : grid L N l a n = true) : Bound L N l a (a+n) := by
  induction n with
  | zero =>
    intro x hx
    have eq : x = node N a := le_antisymm hx.2 hx.1
    rw [eq]
    rw [grid] at e
    have t := clear_bound h e
    exact (le_add_of_nonneg_right (by positivity : 0 ≤
      ((curv L:ℝ)/(R:ℝ)^2)*(1/(N:ℝ))^2/8)).trans t
  | succ n ih =>
    rw [grid,Bool.and_eq_true] at e
    have q := grid_last e.1
    exact (ih e.1).join (fun _ hx ↦ cell h q e.2 hx)

end
end Ruler170.Branches.Trees.Phases

open Ruler170.Branches.Trees.Phases
#check @grid_sound
#print axioms clear_bound
#print axioms cell
#print axioms grid_sound
