module

public import Ruler170.JetMove

/-!
# Bernstein weights and the first moment recursion
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

open Finset

def wt (n : ℕ) (x : ℝ) (i : ℕ) := x^i*(1-x)^(n-i)*n.choose i
def mean (n : ℕ) (x : ℝ) (f : ℕ → ℝ) := ∑ i ∈ range (n+1), wt n x i * f i

theorem unit_sum (n : ℕ) (x : ℝ) : ∑ i ∈ range (n+1), wt n x i = 1 := by
  simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,
    show x+(1-x) = 1 by ring,one_pow,wt] using (add_pow x (1-x) n).symm

theorem mean_constant (n : ℕ) (x c : ℝ) : mean n x (fun _ ↦ c) = c := by
  rw [mean,← sum_mul,unit_sum,one_mul]

theorem w_rec (n j : ℕ) (p : j ≤ n) (x : ℝ) :
    wt (n+1) x (j+1) * ((j:ℝ)+1) = wt n x j * x * ((n:ℝ)+1) := by
  have H : (n+1).choose (j+1) * (j+1) = n.choose j * (n+1) := by
    rw [Nat.choose_succ_succ',add_mul,Nat.choose_succ_right_eq,← mul_add]
    congr 1
    omega
  have T : ((n+1).choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)+1) := by
    exact_mod_cast H
  rw [wt,wt,mul_assoc,T,Nat.add_sub_add_right,pow_succ]
  ring

theorem mean_step (n : ℕ) (x c d : ℝ) (F : ℕ → ℝ) :
    mean (n+1) x (fun j ↦ c + d * j * F (j-1) / ((n:ℝ)+1)) =
      c + d*x*mean n x F := by
  unfold mean
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul,unit_sum,one_mul]
  congr 1
  rw [sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,add_zero,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one]
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have h := w_rec n j (Nat.le_of_lt_succ (mem_range.mp hj)) x
  field_simp
  linear_combination d * F j * h

end

end Ruler170.Jets
#print axioms Ruler170.Jets.mean_step
