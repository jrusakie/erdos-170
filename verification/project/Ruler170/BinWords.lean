module

public import Ruler170.Subdivision
public import Ruler170.BinomialRow

/-! # Exact signed ranges of the dot products and the subdivision rows -/

@[expose] public section
open Real Set Finset
noncomputable section

namespace Ruler170.Bernstein

def U : ℤ := 2^60

theorem unit_pos : (0:ℝ) < U := by norm_num [U]

variable {ι : Type} [Fintype ι]

def combine (w : ι → ℤ) (c : ι → Data) (i : ℕ) := (∑ j, w j*c j i)/U

theorem dot_bound {w v : ι → ℤ} (a : ∑ j, |w j| ≤ U) (t : ∀ j, |v j| ≤ 3*U)
    (J : Finset ι) : |∑ j ∈ J, w j * v j| ≤ 3*U^2 := by
  calc
    _ ≤ ∑ j ∈ J, |w j*v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, |w j| * (3*U) := by
      exact sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (t i) (abs_nonneg _)
    _ ≤ ∑ j, |w j| * (3*U) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by unfold U; positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right a (by unfold U; norm_num : (0:ℤ) ≤ 3*U)).trans_eq (by ring)

theorem word_bounds {w : ι → ℤ} {c : ι → Data} (a : ∑ j, |w j| ≤ U)
    (i : ℕ) (t : ∀ j, |c j i| ≤ 3*U) (J : Finset ι) :
    |∑ j ∈ J, w j*c j i| < 2^127 ∧ |combine w c i| ≤ 3*U := by
  have P := dot_bound a t univ
  refine ⟨(dot_bound a t J).trans_lt (by norm_num [U]),?_⟩
  unfold U at P
  unfold combine U
  norm_num [abs_le] at P ⊢
  omega

theorem average_bounds {x y : ℤ} (a : |x| ≤ 3*U) (b : |y| ≤ 3*U) :
    |x+y| < 2^63 ∧ |x-y| < 2^63 ∧ |(x+y)/2| ≤ 3*U := by
  norm_num [U,abs_le,abs_lt] at *
  omega

theorem rounded_abs (n : ℕ) (p : Data) (t : ∀ i ≤ n, |p i| ≤ 3*U) :
    |rounded n p| ≤ 3*U := by
  induction n generalizing p with
  | zero => exact t _ le_rfl
  | succ n ih =>
    rw [rounded]
    exact ih _ fun i hi ↦ (average_bounds (t i (by omega)) (t (i+1) (by omega))).2.2

theorem scaled_le (w : ι → ℤ) (c : ι → Data) (i : ℕ) :
    row (combine w c) i ≤ (∑ j, (w j:ℝ)*row (c j) i)/(U:ℝ) := by
  rw [le_div_iff₀ unit_pos]
  unfold row combine
  have H : ((∑ j, w j*c j i) / U) * U ≤ ∑ j, w j*c j i := by
    norm_num [U]
    omega
  exact_mod_cast H

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.word_bounds
#print axioms Ruler170.Bernstein.scaled_le
