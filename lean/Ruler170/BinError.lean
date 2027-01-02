module

public import Ruler170.BinWords

/-! # Error of a residual assembled with scale 2^60 -/

@[expose] public section
open Real Set Finset
noncomputable section

namespace Ruler170.Bernstein

variable {ι : Type} [Fintype ι] {x : ℝ} {n : ℕ}

theorem evaluated (w : ι → ℤ) (c : ι → Data) (u : x ∈ Icc (0:ℝ) 1) :
    atZero n x (row (combine w c)) * U ≤
      ∑ j, (w j:ℝ)*atZero n x (row (c j)) := by
  simp only [formula,mul_sum]
  rw [sum_comm (s := univ) (t := range (n+1)),sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have e : 0 ≤ basis n i x :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg u.1 _))
      (pow_nonneg (sub_nonneg.mpr u.2) _)
  have H := mul_le_mul_of_nonneg_left ((le_div_iff₀ unit_pos).mp (scaled_le w c i)) e
  rw [mul_assoc]
  refine H.trans_eq ?_
  simp only [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

theorem term_error {T a f w c : ℝ} (t : 0 < T)
    (p : |U*a/T-w| ≤ 1) (r : |f| ≤ 1) (s : |U*f-c| ≤ 2) :
    w*c*T ≤ (U:ℝ)^2*(a*f) + U*T + 2*T*|w| := by
  have E := mul_le_mul p r (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at E
  have A := (abs_le.mp E).1
  have B := (abs_le.mp (show |w*(U*f-c)| ≤ |w| * 2 from by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left s (abs_nonneg _))).1
  field_simp at A
  linarith only [mul_le_mul_of_nonneg_left A unit_pos.le,mul_le_mul_of_nonneg_right B t.le]

def cost (b : ℤ) (n : ℕ) (T : ℝ) := ((b:ℝ)-n-2)*T/(U:ℝ)

theorem bound {T l r : ℝ} {b : ℤ} {w : ι → ℤ} {c : ι → Data} {a f : ι → ℝ}
    (t : 0 < T) (p : ∀ j, |U*a j/T-w j| ≤ 1) (q : ∑ j, |w j| ≤ U)
    (m : ∀ j, |f j| ≤ 1) (e : ∀ j, |U*f j-atZero n x (row (c j))| ≤ 2)
    (u : x ∈ Icc (0:ℝ) 1) (d : l < r) (v : 32*x ∈ Icc l r)
    (h : Proof n b (combine w c) l r) :
    cost b (Fintype.card ι) T ≤ ∑ j, a j*f j := by
  have B := (mul_le_mul_of_nonneg_right (h.lower x u d v) unit_pos.le).trans (evaluated w c u)
  have K := mul_le_mul_of_nonneg_right B t.le
  rw [sum_mul] at K
  have A := K.trans (sum_le_sum fun j _ ↦ term_error t (p j) (m j) (e j))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at A
  rw [← mul_sum] at A
  have Q : ∑ j, |(w j:ℝ)| ≤ ↑U := by exact_mod_cast q
  rw [cost,div_le_iff₀ unit_pos]
  apply le_of_mul_le_mul_left _ unit_pos
  linarith only [A,mul_le_mul_of_nonneg_left Q (by positivity : 0 ≤ 2*T)]

theorem approximation {f : ℝ} {c : Data} {p : Row} (u : x ∈ Icc (0:ℝ) 1)
    (h : |U*f-atZero n x p| ≤ 1) (b : ∀ i ≤ n, |p i-c i| ≤ 1) :
    |U*f-atZero n x (row c)| ≤ 2 := by
  refine (abs_sub_le _ (atZero n x p) _).trans ?_
  exact (add_le_add h (coef_error u p (row c) b)).trans (by norm_num)

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.bound
#print axioms Ruler170.Bernstein.approximation
