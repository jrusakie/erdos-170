module

public import Ruler170.LanesApproximation

/-!
# Transferring both integer budgets to the real correction
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

open Matrix Ruler170.Stationary.Mesh
noncomputable section

theorem S_pos : (0:ℝ) < S := by norm_num [S]

theorem real_total (v : ℕ → ℕ) (k : ℕ) (t : ℝ)
    (test : (∑ i ∈ range 400, v i)*100000 ≤ k*S)
    (h : (k:ℝ) = t*100000) :
    ∑ i : Idx, (v i.val:ℝ)/S ≤ t := by
  have E : (∑ i ∈ range 400, (v i:ℝ))*100000 ≤ (k:ℝ)*S := by exact_mod_cast test
  rw [h] at E
  rw [← sum_div,Fin.sum_univ_eq_sum_range (fun i ↦ (v i:ℝ)),div_le_iff₀ S_pos]
  linarith only [E]

theorem absolute (u : Vec) (i j : Idx) :
    |correction u i j| ≤ ((part (atIndex u i.val).1 (atIndex u i.val).2 j.val:ℕ):ℝ)/S := by
  unfold correction
  rw [of_apply,abs_div,abs_of_pos S_pos,part,Nat.cast_add]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
    simp only [Nat.abs_cast,le_refl])) S_pos.le

variable {u : Vec} {d : Data} (A : Certified d u)
include A

theorem row_norm (i : Idx) : ∑ j : Idx, |correction u i j| ≤ 2.76899 :=
  (sum_le_sum fun j _ ↦ absolute u i j).trans
    (real_total _ _ _ (A.row_sum i.val i.isLt) (by norm_num))

theorem col_norm (j : Idx) : ∑ i : Idx, |correction u i j| ≤ 1.63849 :=
  (sum_le_sum fun i _ ↦ absolute u i j).trans
    (real_total (fun i ↦ part (atIndex u i).1 (atIndex u i).2 j.val) _ _
      (A.col_sum j.val j.isLt) (by norm_num))

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.col_norm
