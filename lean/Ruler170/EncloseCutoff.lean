module

public import Ruler170.EncloseToll

/-!
# Which cells can straddle the last endpoint
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

open Finset
open Ruler170.Stationary.Mesh

variable {t : ℝ} (s : 0 ≤ t) (u : t ≤ 0.096)

theorem radius (u : t ≤ 0.096) : (1+t)*H ≤ 0.00231 := by
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_right u 1) H_pos)
  norm_num [H,dx,b₀]

theorem at_most (i : Idx) : (i.val:ℝ) ≤ 399 := by
  exact_mod_cast (show i.val ≤ 399 by omega)

theorem difference (k : Side) (i j : Idx) : Mesh.diff k (node i) (node j) ≤ 0.84 := by
  have E (a b : Idx) : node a - node b ≤ 0.84 := by
    unfold node Mesh.left
    have l := mul_le_mul_of_nonneg_right (at_most a) H_pos
    have r := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b.val) H_pos
    unfold H at l r
    linarith only [l,r,show 399*dx b₀ ≤ 0.84 by norm_num [dx,b₀]]
  cases k
  · exact E j i
  · exact E i j

theorem form (i j : Idx) :
    node i + node j = 2*b₀ + ((i.val+j.val+1:ℕ):ℝ)*H := by
  rw [plus_eq]
  push_cast
  ring

include s u in
theorem sum_charge (i j : Idx) (y : ℝ) (e : |y-(node i+node j)| ≤ (1+t)*H) :
    |seed.val y - seed.val (node i+node j)| ≤ cost H t (node i+node j) + both i j := by
  have p := H_pos
  have a : t ≤ 1 := u.trans (by norm_num)
  have L := abs_le.mp (e.trans (radius u))
  rcases le_or_gt (i.val+j.val+1) 322 with m|m
  · have c : node i+node j ≤ 0.997 := by
      rw [form]
      have r : ((i.val+j.val+1:ℕ):ℝ) ≤ 322 := by exact_mod_cast m
      refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right r p) _) ?_
      norm_num [H,dx,b₀]
    exact (smooth p s a _ _ e (by linarith only [c]) (by linarith only [L.2,c])).trans
      (le_add_of_nonneg_right (both_nonneg _ _))
  rcases lt_or_ge (i.val+j.val+1) 325 with n|n
  · exact (over_one p s _ _).trans (add_le_add_right (charge i j m n) _)
  have c : 1.0025 ≤ node i+node j := by
    rw [form]
    have r : (325:ℝ) ≤ ((i.val+j.val+1:ℕ):ℝ) := by exact_mod_cast n
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right r p) _)
    norm_num [H,dx,b₀]
  have j₁ : 1 < y := by linarith only [L.1,c]
  have j₂ : 1 < node i+node j := by linarith only [c]
  rw [h_piece.off _ (fun h ↦ j₁.not_ge h.2),h_piece.off _ (fun h ↦ j₂.not_ge h.2),
    sub_zero,abs_zero]
  exact add_nonneg (le_trans (by norm_num) (cost_floor p s _)) (both_nonneg _ _)

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.sum_charge
