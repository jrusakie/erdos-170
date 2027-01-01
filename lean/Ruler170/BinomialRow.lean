module

public import Ruler170.Casteljau

/-! # The polynomial represented by a row -/

@[expose] public section
open Real Set Finset
noncomputable section

namespace Ruler170.Bernstein

def basis (n i : ℕ) (x : ℝ) := (n.choose i : ℝ)*x^i*(1-x)^(n-i)

theorem step (n i : ℕ) (x : ℝ) (h : i ≤ n) :
    basis (n+1) (i+1) x = basis n i x*x + basis n (i+1) x*(1-x) := by
  unfold basis
  rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ]
  rcases h.eq_or_lt with rfl|e
  · simp [pow_succ]
  rw [show n-i=n-(i+1)+1 by omega,pow_succ x,pow_succ (1-x)]
  ring

theorem formula (n : ℕ) (x : ℝ) (p : Row) :
    atZero n x p = ∑ i ∈ range (n+1), basis n i x * p i := by
  induction n generalizing p with
  | zero => simp [basis,atZero]
  | succ n ih =>
    rw [atZero,ih,sum_range_succ' (fun i ↦ basis (n+1) i x * p i)]
    have E : ∀ i ∈ range (n+1), basis (n+1) (i+1) x * p (i+1) =
        basis n i x * (x*p (i+1)) + basis n (i+1) x * ((1-x)*p (i+1)) := by
      intro i hi
      rw [step n i x (by simpa using hi)]
      ring
    rw [sum_congr rfl E,sum_add_distrib,add_assoc]
    have w : basis (n+1) 0 x * p 0 = basis n 0 x * ((1-x)*p 0) := by
      simp [basis,pow_succ]
      ring
    have z : basis n (n+1) x = 0 := by
      simp [basis]
    rw [w,← sum_range_succ' (fun i ↦ basis n i x * ((1-x)*p i)),sum_range_succ
      (fun i ↦ basis n i x * ((1-x)*p i)),z,zero_mul,add_zero,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [advance]
    ring

theorem total (n : ℕ) (x : ℝ) : ∑ i ∈ range (n+1), basis n i x = 1 := by
  simpa only [formula,mul_one] using constant_row n x 1

theorem coef_error {n : ℕ} {x B : ℝ} (a : x ∈ Icc (0:ℝ) 1) (p q : Row)
    (h : ∀ i ≤ n, |p i-q i| ≤ B) :
    |atZero n x p-atZero n x q| ≤ B := by
  rw [formula,formula,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range (n+1), |basis n i x*p i-basis n i x*q i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n+1), basis n i x*B := by
      refine sum_le_sum fun i hi ↦ ?_
      have e : 0 ≤ basis n i x :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg a.1 _))
          (pow_nonneg (sub_nonneg.mpr a.2) _)
      rw [← mul_sub,abs_mul,abs_of_nonneg e]
      exact mul_le_mul_of_nonneg_left (h i (by simpa using hi)) e
    _ = _ := by rw [← sum_mul,total,one_mul]

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.formula
#print axioms Ruler170.Bernstein.coef_error
