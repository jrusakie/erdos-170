module

public import Mathlib.Tactic

/-!
# An integer Gram test for an arbitrary real symmetric form

Only the checked entry errors and the row margins are hypotheses.
In particular the origin of the suggested factor is immaterial.
-/

@[expose] public section
noncomputable section

namespace Ruler170.Gram

variable {ι : Type} [Fintype ι]

def value (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, A i j * x i * x j
def norm2 (x : ι → ℝ) := ∑ i, x i ^2
def product (L : ι → ι → ℤ) (i j : ι) := ∑ k, L i k * L j k

theorem energy (L : ι → ι → ℤ) (x : ι → ℝ) :
    0 ≤ value (fun i j ↦ (product L i j:ℝ)) x := by
  have E : value (fun i j ↦ (product L i j:ℝ)) x =
      ∑ k, (∑ i, (L i k:ℝ)*x i)^2 := by
    unfold value product
    simp only [Int.cast_sum,Int.cast_mul,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [E]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem intermediate (L : ι → ι → ℤ) (h : ∀ i, ∑ j, (L i j)^2 < (2:ℤ)^60)
    (i j : ι) (s : Finset ι) :
    |∑ k ∈ s, L i k * L j k| < (2:ℤ)^60 := by
  have E (a : ι) : ∑ k ∈ s, (L a k)^2 < (2:ℤ)^60 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ ↦ sq_nonneg _)).trans_lt (h a)
  have A := Finset.sum_nonneg (s := s) fun k _ ↦ sq_nonneg (L i k-L j k)
  have B := Finset.sum_nonneg (s := s) fun k _ ↦ sq_nonneg (L i k+L j k)
  simp only [sub_sq,add_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,← Finset.mul_sum] at A B
  exact abs_lt.mpr ⟨by linarith only [E i,E j,B],by linarith only [E i,E j,A]⟩

variable [DecidableEq ι]

def signed (A : ι → ι → ℝ) (i j : ι) : ℝ := if i=j then A i j else -|A i j|

theorem dd (A : ι → ι → ℝ) (sym : ∀ i j, A i j = A j i)
    (margin : ∀ i, 0 ≤ ∑ j, signed A i j) (x : ι → ℝ) : 0 ≤ value A x := by
  have X : 0 ≤ ∑ i, ∑ j, signed A i j*x i^2 := by
    simp_rw [← Finset.sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (margin i) (sq_nonneg _)
  have Y : 0 ≤ ∑ i, ∑ j, signed A i j*x j^2 := by
    rw [Finset.sum_comm]
    refine X.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases h : i=j
    · subst j; rfl
    simp only [signed,ite_eq_right h,ite_eq_right (Ne.symm h),sym j i]
  have E : (∑ i, ∑ j, (signed A i j*x i^2 + signed A i j*x j^2)) ≤
      ∑ i, ∑ j, 2*(A i j * x i * x j) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : i = j
    · subst j
      simp only [signed,ite_true]
      exact le_of_eq (by ring)
    rw [signed,ite_eq_right h]
    rcases le_total 0 (A i j) with l|l
    · rw [abs_of_nonneg l]
      linarith only [mul_nonneg l (sq_nonneg (x i+x j))]
    rw [abs_of_nonpos l]
    linarith only [mul_nonpos_of_nonpos_of_nonneg l (sq_nonneg (x i-x j))]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at E
  unfold value
  linarith only [X,Y,E]

end Ruler170.Gram
#print axioms Ruler170.Gram.dd
