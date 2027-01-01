module

public import Ruler170.LanesDefect

/-!
# Real entrywise defect and a uniform bound in both matrix norms
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

open Matrix Ruler170.Stationary.Mesh
noncomputable section

theorem defect_scale (M W : Mat) (i j : Idx) :
    (M-W*shifted a₀ M) i j = M i j - (a₀*W i j+(W*M) i j) := by
  rw [shifted,Matrix.mul_add,Matrix.mul_smul,mul_one,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]

theorem mass_entry (W : Mat) (i j : Idx) : |W i j| ≤ ∑ k, |W i k| :=
  single_le_sum (f:=fun k ↦ |W i k|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)

variable {u : Vec} {d : Data} (A : Certified d u) (B : Samples d)
include A B

theorem product_error (i j : Idx) :
    |(S:ℝ)*(correction u * exactMat) i j - (correction u * approx d) i j| ≤
      2.76899*64 := by
  rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ k, |(S:ℝ)*(correction u i k * exactMat k j) - correction u i k * approx d k j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |correction u i k| * 64 := by
      refine sum_le_sum fun k _ ↦ ?_
      rw [mul_left_comm,← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (approx_error B k j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row_norm A i) (by norm_num)

theorem entry_error (i j : Idx) :
    |(exactMat - correction u * shifted a₀ exactMat) i j| ≤ 0.0000000025 := by
  have P := abs_le.mp (product_error A B i j)
  have Q := abs_le.mp (approx_error B i j)
  have L := abs_le.mp (real_defect A i j)
  have N := (mass_entry (correction u) i j).trans (row_norm A i)
  have M := abs_le.mp (show |((S:ℝ)*a₀-d.z)*correction u i j| ≤ 1*2.76899 by
    rw [abs_mul]
    exact mul_le_mul B.fixed N (abs_nonneg _) (by norm_num))
  have C : (K:ℝ)/S + 2.76899*64 + 64 + 1*2.76899 ≤ (S:ℝ)*0.0000000025 := by
    norm_num [K,S]
  rw [defect_scale]
  apply le_of_mul_le_mul_left _ S_pos
  rw [← abs_of_pos S_pos,← abs_mul,abs_of_pos S_pos,abs_le]
  constructor <;> linarith only [P.1,P.2,Q.1,Q.2,L.1,L.2,M.1,M.2,C]

theorem both_norms :
    (∀ i, ∑ j, |(exactMat - correction u * shifted a₀ exactMat) i j| ≤ 0.000001) ∧
    (∀ j, ∑ i, |(exactMat - correction u * shifted a₀ exactMat) i j| ≤ 0.000001) := by
  have H : ∑ _ : Idx, (0.0000000025:ℝ) ≤ 0.000001 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  exact ⟨fun i ↦ (sum_le_sum fun j _ ↦ entry_error A B i j).trans H,
    fun j ↦ (sum_le_sum fun i _ ↦ entry_error A B i j).trans H⟩

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.entry_error
