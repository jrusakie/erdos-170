module

public import Ruler170.Perturbation
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A finite certificate for a matrix of sample values

The entries of W may be arbitrary. The two row tests imply invertibility
without a determinant test, an assumption about rounding, or a call to a
numerical linear algebra library.
-/

@[expose] public section
open Matrix
noncomputable section

namespace Ruler170.Stationary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shifted (a : ℝ) (M : Matrix ι ι ℝ) := a • (1 : Matrix ι ι ℝ) + M

theorem shifted_value (a : ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (shifted a M *ᵥ x) i = a*x i + (M *ᵥ x) i := by
  simp [shifted,add_mulVec,smul_mulVec,one_mulVec]

structure Rows (a w Q : ℝ) (M : Matrix ι ι ℝ) : Prop where
  alpha : 0.000001 < a
  capacity : 0 ≤ w
  pos : 0 ≤ Q
  cost : 1 + w ≤ (a - 0.000001)*Q
  witness : ∃ W : Matrix ι ι ℝ, (∀ i, ∑ j, |W i j| ≤ w) ∧
    ∀ i, ∑ j, |(M-W*(shifted a M)) i j| ≤ 0.000001

namespace Rows

omit [DecidableEq ι] in
private theorem row {X : Matrix ι ι ℝ} {w c : ℝ} (v : ι → ℝ)
    (test : ∀ i, ∑ j, |X i j| ≤ w) (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) (i : ι) :
    |(X *ᵥ v) i| ≤ w*c := by
  calc
    _ ≤ ∑ j, |X i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |X i j| * c := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
    _ ≤ w*c := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (test i) hc

variable {a w Q : ℝ} {M : Matrix ι ι ℝ} (test : Rows a w Q M)
include test

theorem weighted (x : ι → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h : ∀ i, |(shifted a M *ᵥ x) i| ≤ E) (i : ι) :
    |(M *ᵥ x) i| ≤ w*E + 0.000001*‖x‖ := by
  obtain ⟨W,hw,hd⟩ := test.witness
  have hc := row _ hw he h i
  have hp := row x hd (norm_nonneg x) (fun j ↦ by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x j) i
  rw [sub_mulVec,← mulVec_mulVec,Pi.sub_apply] at hp
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1,(abs_le.mp hc).1],
    by linarith only [(abs_le.mp hp).2,(abs_le.mp hc).2]⟩)

theorem bound (x : ι → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h : ∀ i, |(shifted a M *ᵥ x) i| ≤ E) : ‖x‖ ≤ Q*E := by
  have ha : 0 < a := by linarith only [test.alpha]
  have hx : a*‖x‖ ≤ E + (w*E + 0.000001*‖x‖) := by
    rw [mul_comm a, ← le_div_iff₀ ha]
    have hw := test.capacity
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs, le_div_iff₀ ha,mul_comm _ a,← abs_of_pos ha,← abs_mul]
    have hi := h i
    rw [shifted_value] at hi
    have hm := test.weighted x E he h i
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hi).1,(abs_le.mp hm).2],
      by linarith only [(abs_le.mp hi).2,(abs_le.mp hm).1]⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr test.alpha)
  linarith only [hx,mul_le_mul_of_nonneg_right test.cost he]

theorem solve (v : ι → ℝ) : ∃ x, shifted a M *ᵥ x = v := by
  have inj : Function.Injective (shifted a M).mulVecLin := by
    intro x y he
    have e : shifted a M *ᵥ (x-y) = 0 := by
      change shifted a M *ᵥ x = shifted a M *ᵥ y at he
      rw [mulVec_sub,he,sub_self]
    have c := test.bound (x-y) 0 (le_refl _) (by simp [e])
    rw [mul_zero] at c
    exact sub_eq_zero.mp (norm_le_zero_iff.mp c)
  exact (LinearMap.injective_iff_surjective.mp inj) v

end Rows
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Rows.solve
