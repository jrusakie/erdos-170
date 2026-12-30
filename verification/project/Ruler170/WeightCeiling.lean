module

public import Ruler170.WeightFeasible

/-! Rounding a continuous extremizer up preserves every integer inequality. -/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
noncomputable section
namespace Ruler170.Weights
open Stationary

structure Rounds (m A : ℕ) (v : ℕ → ℕ) (a : ℝ) (h : ℝ → ℝ) : Prop where
  head : A = ⌈a*m^2⌉₊
  tail : ∀ i < m, v i = ⌈h (edge m (i+1))*m⌉₊

variable {m A : ℕ} {a b : ℝ} {h : ℝ → ℝ} {v : ℕ → ℕ}
    (hm : 0 < m) (p : Candidate a b h) (r : Rounds m A v a h)

include hm r in
theorem Rounds.head_le : a ≤ (A:ℝ)/m^2 := by
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)^2),r.head]
  exact Nat.le_ceil _

include hm r in
theorem Rounds.tail_le (i : ℕ) (hi : i < m) : h (edge m (i+1)) ≤ (v i:ℝ)/m := by
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),r.tail i hi]
  exact Nat.le_ceil _

include p in
theorem positive_lag {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ a*h x + phi h x := by
  rcases le_total b x with e | e
  · exact (p.eqn x ⟨e,hx.2⟩).ge
  exact (p.profile.phi_lower (Profile.window p.atom (axis_bounds p.start).1) hx.1 e).trans
    (le_add_of_nonneg_left (mul_nonneg p.atom_pos.le (p.nonneg x)))

include hm p r

theorem Rounds.ordered : Ordered m v := by
  intro i hi j hj hij
  rw [Finset.mem_range] at hi hj
  rw [r.tail i hi,r.tail j hj]
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact p.monotone ((edge_le hm hi).trans_eq (last hm))
    ((edge_le hm hj).trans_eq (last hm)) (edge_le hm (Nat.succ_le_succ hij))

theorem Rounds.major (x : ℝ) : h x ≤ density m v x := by
  by_cases e : x ∈ Icc (0:ℝ) 1
  · rw [density,indicator_of_mem e]
    obtain ⟨l,u⟩ := right_edge hm e.2
    exact (p.monotone e.2 u l).trans (r.tail_le hm _ (index_lt hm e.2))
  rw [p.off x (fun H ↦ e ⟨p.start_pos.le.trans H.1,H.2⟩)]
  exact density_nonneg hm v x

theorem Rounds.correlation (t : ℝ) : phi h t ≤ phi (density m v) t := by
  have P := (trial hm v A).piece
  apply integral_mono (p.piece.product p.integrable t) (P.product P.integrable t)
  exact fun x ↦ mul_le_mul (r.major hm p x) (r.major hm p (x+t))
    (p.nonneg _) (density_nonneg hm _ _)

theorem Rounds.valid : Valid m A v := by
  refine ⟨r.ordered hm p,fun j hj ↦ ?_⟩
  rw [Finset.mem_range] at hj
  have e : edge m (j+1) ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold edge; positivity,(edge_le hm hj).trans_eq (last hm)⟩
  have H := (positive_lag p e).trans (add_le_add
    (mul_le_mul (r.head_le hm) (r.tail_le hm j hj) (p.nonneg _) (by positivity))
    (r.correlation hm p _))
  rw [← tally_eq hm,le_div_iff₀ (by positivity : 0 < (m:ℝ)^3),one_mul] at H
  exact_mod_cast H

end Ruler170.Weights
#print axioms Ruler170.Weights.Rounds.valid
