module

public import Ruler170.LanesNode

/-!
# Each rounded sample is within 32 units of its real value
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

def spot (m y : ℕ) (u : Panel) :=
  if 400*u.l ≤ m ∧ m ≤ 400*u.r then
    decide (|valueZ m u - (y:ℤ)*denom u| ≤ 32*denom u) else true

def hit (m y : ℕ) :=
  if 400*knot ≤ m ∧ m ≤ 400*B then input.all (spot m y) else Nat.beq y 0

theorem point (m l r : ℕ) :
    location m ∈ Icc (edge l) (edge r) ↔ 400*l ≤ m ∧ m ≤ 400*r := by
  have P := base_pos
  rw [Set.mem_Icc,location,edge,edge]
  have C : 0 < 400*(B:ℝ) := by positivity
  rw [div_le_div_iff₀ P C,div_le_div_iff₀ C P]
  rw [show (l:ℝ)*(400*B) = 400*l*B by ring,show (r:ℝ)*(400*B) = 400*r*B by ring,
    mul_le_mul_iff_left₀ P,mul_le_mul_iff_left₀ P]
  norm_cast

theorem distance {m y : ℕ} (a : hit m y = true) :
    |(S:ℝ)*(H*seed.val (location m)) - y| ≤ 32 := by
  have E := Data.ok forward_ok
  simp only [forward] at E
  have A := point m knot B
  rw [knot_eq,edge_end] at A
  unfold hit at a
  split at a
  · next e =>
    obtain ⟨u,i,t,g⟩ := Chain.present E (A.mpr e)
    have K := (Chain.inside E i).2.1
    have V := List.all_eq_true.mp a u i
    rw [spot,ite_eq_left ((point _ _ _).mp t)] at V
    have Z := of_decide_eq_true V
    have L : |(valueZ m u:ℝ) - (y:ℝ)*denom u| ≤ 32*(denom u:ℝ) := by exact_mod_cast Z
    rw [scaled_value m u K,← sub_mul,abs_mul,abs_of_pos (denom_pos u K)] at L
    rw [seed,g]
    exact (mul_le_mul_iff_left₀ (denom_pos u K)).mp L
  · next e =>
    rw [h_piece.off _ (fun j ↦ e (A.mp j)),Nat.eq_of_beq_eq_true a]
    norm_num

end Ruler170.Lanes
#print axioms Ruler170.Lanes.distance
