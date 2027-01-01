module

public import Ruler170.LanesCosts

/-!
# Interpreting the shifted product before perturbing the data
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

open Matrix Ruler170.Stationary.Mesh
noncomputable section

theorem action_real (d : Data) (x : ℕ) (j : Idx) :
    (d.action x j.val:ℝ) = d.z*(digit x j.val:ℝ) +
    ∑ k : Idx, (digit x k.val:ℝ)*approx d k j := by
  rw [Data.action,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  congr 1
  exact sum_congr rfl fun k _ ↦ Nat.cast_mul _ _

theorem difference_real (d : Data) (u : Vec) (i j : Idx) :
    (d.action (atIndex u i.val).1 j.val:ℝ) - d.action (atIndex u i.val).2 j.val =
      (S:ℝ) * (d.z*correction u i j + (correction u * approx d) i j) := by
  have E (k : Idx) :
      (digit (atIndex u i.val).1 k.val:ℝ) - digit (atIndex u i.val).2 k.val =
      (S:ℝ)*correction u i k := by
    rw [correction,of_apply,mul_div_cancel₀ _ S_pos.ne']
  rw [action_real _ _ j,action_real _ _ j,add_sub_add_comm,← mul_sub,E,mul_add,
    Matrix.mul_apply,← sum_sub_distrib,mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun k _ ↦ by rw [← sub_mul,E,mul_assoc]

theorem real_defect {u : Vec} {d : Data} (A : Certified d u) (i j : Idx) :
    |approx d i j - (d.z*correction u i j + (correction u * approx d) i j)| ≤
      (K:ℝ)/S := by
  obtain ⟨w,hw,q⟩ := Data.error A.valid (A.row i.val i.isLt) _ j.isLt
  have H : (K:ℝ)+S*approx d i j + (d.action (atIndex u i.val).2 j.val:ℝ) =
      (d.action (atIndex u i.val).1 j.val:ℝ) + w := by
    rw [approx,of_apply]
    exact_mod_cast q
  have L : (w:ℝ) ≤ 2*K := by exact_mod_cast hw
  rw [le_div_iff₀ S_pos,mul_comm,← abs_of_pos S_pos,← abs_mul,
    mul_sub,← difference_real]
  exact abs_le.mpr ⟨by linarith only [H,Nat.cast_nonneg (α:=ℝ) w],by linarith only [H,L]⟩

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.real_defect
