module

public import Ruler170.Polar

/-! # Phase of a positive measure carried by a short arc -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic

def coord (t x : ℝ) := t*(x-1/2)

theorem normal_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t θ : ℝ) :
    (∫ x, sin (t*(x-1/2)-θ) ∂μ) = normal μ t θ := by
  have i := (good_c t).integrable μ
  have j := (good_d t).integrable μ
  unfold c at i
  unfold d at j
  simp_rw [sin_sub]
  rw [integral_sub (j.mul_const _) (i.mul_const _),integral_mul_const,integral_mul_const]
  rfl

theorem rotate (μ : Measure ℝ) (t φ θ : ℝ) :
    project μ t θ = project μ t φ*cos (θ-φ) + normal μ t φ*sin (θ-φ) := by
  unfold project normal
  rw [cos_sub,sin_sub]
  linear_combination -(re μ t * cos θ + im μ t * sin θ) * sin_sq_add_cos_sq φ

theorem length (μ : Measure ℝ) (t φ : ℝ) :
    project μ t φ ^ 2 + normal μ t φ ^ 2 = power μ t := by
  unfold project normal power
  linear_combination (re μ t ^ 2 + im μ t ^ 2) * sin_sq_add_cos_sq φ

theorem narrow {μ : Measure ℝ} [IsFiniteMeasure μ] {a t : ℝ}
    (m : ∀ᵐ x ∂μ, x ∈ Icc 0 a) (l : 0 ≤ a) (p : 0 < t) (h : t*a < π) :
    ∃ b ∈ Icc 0 a, ∀ u, project μ t (coord t u) = √(power μ t)*cos (t*(u-b)) := by
  let f := fun x ↦ normal μ t (coord t x)
  have f₀ : 0 ≤ f 0 := by
    unfold f
    rw [← normal_integral]
    apply integral_nonneg_of_ae
    filter_upwards [m] with x hx
    refine sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> unfold coord
    · linarith only [mul_nonneg p.le hx.1]
    linarith only [mul_le_mul_of_nonneg_left hx.2 p.le,h]
  have f₁ : f a ≤ 0 := by
    unfold f
    rw [← normal_integral]
    apply integral_nonpos_of_ae
    filter_upwards [m] with x hx
    refine sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;> unfold coord
    · linarith only [mul_le_mul_of_nonneg_left hx.2 p.le]
    linarith only [mul_nonneg p.le hx.1,h]
  have c : ContinuousOn f (Icc 0 a) := by unfold f normal coord; fun_prop
  obtain ⟨b,hb,eq⟩ := intermediate_value_Icc' l c (show (0:ℝ) ∈ Icc (f a) (f 0) from ⟨f₁,f₀⟩)
  change normal μ t (coord t b) = 0 at eq
  have R (u : ℝ) : project μ t (coord t u) = project μ t (coord t b)*cos (t*(u-b)) := by
    rw [rotate _ _ (coord t b),eq,zero_mul,add_zero,
      show coord t u - coord t b = t*(u-b) by unfold coord; ring]
  have M : 0 ≤ project μ t (coord t (a/2)) := by
    rw [← projected]
    apply integral_nonneg_of_ae
    filter_upwards [m] with x hx
    apply cos_nonneg_of_mem_Icc
    unfold coord
    constructor <;> linarith only [mul_nonneg p.le hx.1,mul_le_mul_of_nonneg_left hx.2 p.le,h]
  rw [R] at M
  have s : 0 < cos (t*(a/2-b)) := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith only [mul_nonneg p.le hb.1,mul_le_mul_of_nonneg_left hb.2 p.le,h]
  have pos := nonneg_of_mul_nonneg_left M s
  have E := length μ t (coord t b)
  rw [eq,zero_pow (by decide : 2 ≠ 0),add_zero] at E
  refine ⟨b,hb,fun u ↦ ?_⟩
  rw [R,← E,sqrt_sq pos]

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.narrow
