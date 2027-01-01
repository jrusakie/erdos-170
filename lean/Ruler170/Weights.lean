module

public import Ruler170.Grades

/-!
# The scalar majorant and the residual after truncation
-/

@[expose] public section
open Finset
noncomputable section

namespace Ruler170.Stationary.Series

theorem wt_step (n : ℕ) :
    wt (n+1) = 30*((if n = 0 then 0.000004 else 0:ℝ) + 0.013*wt n +
      ∑ p ∈ diagonal n, 2*wt p.1*wt p.2) := by
  have E : (2:ℝ)^n*(∑ p ∈ diagonal n, 2*radius p.1*radius p.2) =
      ∑ p ∈ diagonal n, 2*wt p.1*wt p.2 := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← (index hp).2.2,pow_add,wt,wt]
    ring
  have F : (2:ℝ)^n * (if n = 0 then 0.000004 else 0:ℝ) =
      (if n = 0 then 0.000004 else 0:ℝ) := by split <;> simp_all
  rw [← E,wt,wt,pow_succ,recurrence,rhsSize]
  linarith only [F]

theorem total_step (n : ℕ) :
    total (n+1) ≤ 38*(0.000004 + 0.013*total n + 2*(total n)^2) := by
  have e : (∑ j ∈ range (n+1), ∑ p ∈ diagonal j, 2*wt p.1*wt p.2) ≤ 2*(total n)^2 := by
    rw [collect n _ le_rfl,← rectangle]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro p _ _
    exact mul_nonneg (mul_nonneg (by norm_num) (wt_nonneg _)) (wt_nonneg _)
  have f : (∑ i ∈ range (n+1), (if i = 0 then 0.000004 else 0:ℝ)) = 0.000004 := by
    simp
  unfold total
  rw [sum_range_succ',show wt 0 = 0 by simp [wt,start], add_zero]
  simp_rw [wt_step]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,f,← mul_sum]
  unfold total at e
  have t := total_nonneg n
  have u := sq_nonneg (total n)
  unfold total at t u
  linarith only [e,t,u]

theorem small : ∀ n, total n ≤ 0.001 :=
  Ruler170.Rate.majorant (by simp [total,wt,start]) total_nonneg total_step

theorem unweighted (n : ℕ) : ∑ i ∈ range (n+1), radius i ≤ 0.0005 := by
  have h : 2*(∑ i ∈ range (n+1), radius i) ≤ total n := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = 0
    · simp [hi,start,wt]
    · have hp : (2:ℝ) ≤ 2^i := by
        simpa using pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 1 ≤ i by omega)
      exact mul_le_mul_of_nonneg_right hp (positive i)
  linarith only [h,small n]

theorem tail (n : ℕ) :
    0.013*radius n + ∑ p ∈ high n, 2*radius p.1*radius p.2 ≤
      0.000015*(1/2:ℝ)^n := by
  have b : wt n ≤ 0.001 :=
    (single_le_sum (f := wt) (fun i _ ↦ wt_nonneg i) (mem_range.mpr (Nat.lt_succ_self n))).trans
      (small n)
  have top : (2:ℝ)^n * (∑ p ∈ high n, 2*radius p.1*radius p.2) ≤ 2*(total n)^2 := by
    rw [mul_sum,← rectangle]
    apply le_trans (b := ∑ p ∈ high n, 2*wt p.1*wt p.2)
    · apply sum_le_sum
      intro p hp
      have e : n ≤ p.1+p.2 := (mem_filter.mp hp).2
      have hn := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) e
      rw [pow_add] at hn
      refine (mul_le_mul_of_nonneg_right hn (mul_nonneg (mul_nonneg (by norm_num)
        (positive p.1)) (positive p.2))).trans_eq ?_
      unfold wt
      ring
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro p _ _
      exact mul_nonneg (mul_nonneg (by norm_num) (wt_nonneg _)) (wt_nonneg _)
  have u := pow_le_pow_left₀ (total_nonneg n) (small n) 2
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity)]
  unfold wt at b
  linarith only [b,top,u]

theorem target (k : ℕ) :
    0.000015*(1/2:ℝ)^(k+8) ≤ 0.0000001*(1/2:ℝ)^k := by
  rw [pow_add]
  linarith only [show 0 ≤ (1/2:ℝ)^k by positivity]

end Ruler170.Stationary.Series
#print axioms Ruler170.Stationary.Series.small
#print axioms Ruler170.Stationary.Series.tail
