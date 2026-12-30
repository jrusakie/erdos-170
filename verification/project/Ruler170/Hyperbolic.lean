module

public import Ruler170.CosineFloor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # An elementary rational bound for the cost of the exponential tilt -/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Spectral

theorem tanh_form {s : ℝ} (h : 0 ≤ s) : sinh s ≤ s*cosh s := by
  let f (z : ℝ) := z*cosh z - sinh z
  have E (z : ℝ) : HasDerivAt f (z*sinh z) z := by
    unfold f
    convert (((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z)) using 1
    ring
  have u : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z ↦ z*sinh z) (convex_Ici _)
      (fun z _ ↦ (E z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (E z).hasDerivWithinAt) ?_
    intro z hz
    have H : 0 ≤ z := interior_subset hz
    exact mul_nonneg H (sinh_nonneg_iff.mpr H)
  simpa [f,sub_nonneg] using u self_mem_Ici h h

theorem tilt_cost {z : ℝ} (h : z ∈ Ioo (-(1/20:ℝ)) (1/20)) :
    cosh (2*z)-1 ≤ (800/399)*z^2 := by
  have u : |z| ≤ 1/20 := abs_le.mpr ⟨h.1.le,h.2.le⟩
  have k := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (abs_nonneg z)) (tanh_form (abs_nonneg z)) 2
  rw [← abs_sinh,sq_abs,cosh_abs,mul_pow,sq_abs,cosh_sq] at k
  have a := pow_le_pow_left₀ (abs_nonneg z) u 2
  rw [sq_abs] at a
  rw [cosh_two_mul,cosh_sq]
  linarith only [k,mul_le_mul_of_nonneg_right a (sq_nonneg (sinh z))]

end Ruler170.Spectral
#print axioms Ruler170.Spectral.tilt_cost
