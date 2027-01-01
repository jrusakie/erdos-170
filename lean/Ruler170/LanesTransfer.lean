module

public import Ruler170.LanesIdentity

/-!
# Quantitative passage to the transpose with no second product
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

open Matrix Ruler170.Stationary.Mesh
noncomputable section

open scoped Matrix

def total (X : Mat) (i : Idx) := ∑ j, |X i j|

theorem total_sub (X Y : Mat) (i : Idx) : total (X-Y) i ≤ total X i + total Y i := by
  rw [total,total,total,← sum_add_distrib]
  exact sum_le_sum fun j _ ↦ abs_sub (X i j) (Y i j)

theorem total_one (i : Idx) : total 1 i = 1 := by
  simp [total,Matrix.one_apply,apply_ite abs]

theorem total_mul {X Y : Mat} (c : ℝ) (h : ∀ i, total Y i ≤ c) (i : Idx) :
    total (X*Y) i ≤ total X i * c := by
  unfold total
  simp only [Matrix.mul_apply]
  calc
    _ ≤ ∑ j, ∑ k, |X i k| * |Y k j| := by
      refine sum_le_sum fun j _ ↦ ?_
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun k ↦ X i k * Y k j) univ
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      refine sum_le_sum fun k _ ↦ ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

theorem total_scale (X : Mat) (i : Idx) : total (a₀ • X) i = a₀ * total X i := by
  simp only [total,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num [a₀] : 0 < a₀),
    mul_sum]

theorem transfer {Z W E : Mat} (e : (1-Z) * Eᵀ = a₀ • (Z-Wᵀ))
    (p : ∀ k, total Eᵀ k ≤ 0.000001) (b : ∀ k, total Wᵀ k ≤ 1.63849) (i : Idx) :
    total Z i ≤ 1.6385 := by
  have P := total_mul (X:=1-Z) _ p i
  rw [e,total_scale] at P
  have C := total_sub 1 Z i
  rw [total_one] at C
  have T : total Z i ≤ total (Z-Wᵀ) i + total Wᵀ i := by
    have Q := total_sub Wᵀ (Wᵀ-Z) i
    rw [sub_sub_cancel,add_comm] at Q
    have F : total (Wᵀ-Z) i = total (Z-Wᵀ) i := by
      unfold total
      exact sum_congr rfl fun j _ ↦ abs_sub_comm _ _
    rwa [F] at Q
  unfold a₀ at P
  linarith only [P,C,T,b i]

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.transfer
