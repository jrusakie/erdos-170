module

public import Ruler170.DegreeElevation
public import Ruler170.BinError
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Taylor error of a frequency column in units of 2⁻⁶⁰ -/

@[expose] public section
open Real Set Finset
open scoped ContDiff
noncomputable section

namespace Ruler170.Bernstein

def series (f : ℝ → ℝ) (n : ℕ) (a z : ℝ) :=
  ∑ r ∈ range (n+1), iteratedDeriv r f a * z^r/r.factorial

def column (f : ℝ → ℝ) (a m : ℝ) (k : ℕ) :=
  ∑ r ∈ range (19+1), U*(iteratedDeriv r f a * m^r/r.factorial)*centered 19 r k

theorem column_value (f : ℝ → ℝ) (a m x : ℝ) :
    atZero 19 x (column f a m) = (U:ℝ) * series f 19 a (m*(2*x-1)) := by
  rw [formula]
  simp only [column,series,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have E := centered_value (show r ≤ 19 by have := Finset.mem_range.mp hr; omega) x
  rw [formula] at E
  rw [mul_pow,← E]
  simp only [mul_sum,sum_div]
  exact sum_congr rfl fun i _ ↦ by ring

variable {f : ℝ → ℝ}

theorem exact_series (s : ContDiff ℝ ∞ f) {a b : ℝ} (n : ℕ) (p : a ≠ b) :
    series f n a (b-a) = taylorWithinEval f n (uIcc a b) a b := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [taylorWithinEval_succ,← ih,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc p)
      (s.of_le (by simp)).contDiffAt left_mem_uIcc]
    unfold series
    rw [sum_range_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,smul_eq_mul]
    ring

theorem series_error (s : ContDiff ℝ ∞ f) (p : ∀ t, |iteratedDeriv 20 f t| ≤ 1)
    (a z : ℝ) (hz : |z| ≤ 233/250) : |(U:ℝ)*(f (a+z)-series f 19 a z)| ≤ 1 := by
  by_cases e : z = 0
  · subst z
    have H (n : ℕ) : series f n a 0 = f a := by
      induction n with
      | zero => simp [series]
      | succ n ih => unfold series at *; rw [sum_range_succ,ih]; simp
    rw [H,add_zero,sub_self,mul_zero,abs_zero]
    norm_num
  have h : a ≠ a+z := by intro w; apply e; linarith
  obtain ⟨x,_,E⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 19) h
    (s.of_le (by simp)).contDiffOn
  rw [← exact_series s 19 h,add_sub_cancel_left] at E
  rw [E,abs_mul,abs_of_pos unit_pos,abs_div,abs_mul,abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial (19+1) : ℝ))]
  have K := mul_le_mul (p x) (pow_le_pow_left₀ (abs_nonneg z) hz 20)
    (pow_nonneg (abs_nonneg _) _) zero_le_one
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right K
    (by positivity : 0 ≤ (Nat.factorial 20 : ℝ))) unit_pos.le).trans ?_
  norm_num [U,Nat.factorial]

theorem column_error (s : ContDiff ℝ ∞ f) (p : ∀ t, |iteratedDeriv 20 f t| ≤ 1)
    (a m x : ℝ) (l : |m| ≤ 233/250) (u : x ∈ Icc (0:ℝ) 1) :
    |U*f (a+m*(2*x-1))-atZero 19 x (column f a m)| ≤ 1 := by
  rw [column_value,← mul_sub]
  apply series_error s p
  have h : |2*x-1| ≤ 1 := abs_le.mpr ⟨by linarith [u.1],by linarith [u.2]⟩
  rw [abs_mul]
  exact (mul_le_mul l h (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.column_error
