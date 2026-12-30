module

public import Ruler170.Plancherel

/-! # Plancherel and translation for the integral transform -/

@[expose] public section
open Real MeasureTheory FourierTransform
open scoped ComplexInnerProductSpace
noncomputable section

namespace Ruler170.Spectral

variable {f g : ℝ → ℂ}

theorem square_hat (h : Integrable f) (m : MemLp f 2) :
    Integrable (fun t ↦ ‖𝓕 f t‖^2) := by
  have P : MemLp (𝓕 f) 2 := (Lp.memLp _).ae_eq (agree h m)
  exact (memLp_two_iff_integrable_sq_norm P.aestronglyMeasurable).mp P

theorem inner_hat (h : Integrable f) (m : MemLp f 2) (k : Integrable g) (n : MemLp g 2) :
    (∫ t, (⟪𝓕 f t, 𝓕 g t⟫ : ℂ).re) = ∫ t, (⟪f t,g t⟫ : ℂ).re := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := m.toLp f
  let G : Lp ℂ 2 (volume : Measure ℝ) := n.toLp g
  have R (u v : Lp ℂ 2 (volume : Measure ℝ)) :
      (⟪u,v⟫ : ℂ).re = ∫ t, (⟪u t,v t⟫ : ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) u v)).symm
  have E := congrArg Complex.re (Lp.inner_fourier_eq F G)
  rw [R,R] at E
  refine Eq.trans ?_ (E.trans ?_)
  · apply integral_congr_ae
    filter_upwards [agree h m,agree k n] with t ht hu
    exact congrArg₂ (fun x y : ℂ ↦ (⟪x,y⟫ : ℂ).re) ht.symm hu.symm
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp,n.coeFn_toLp] with t ht hu
  exact congrArg₂ (fun x y : ℂ ↦ (⟪x,y⟫ : ℂ).re) ht hu

def angle (t z : ℝ) := Complex.exp (↑(2*π*t*z)*Complex.I)

theorem shift_hat (f : ℝ → ℂ) (z t : ℝ) :
    𝓕 (fun x ↦ f (x+z)) t = angle t z • 𝓕 f t := by
  rw [fourier_real_eq_integral_exp_smul,fourier_real_eq_integral_exp_smul,← integral_smul,
    ← integral_add_right_eq_self (fun x ↦ angle t z •
      Complex.exp (↑(-2*π*x*t)*Complex.I) • f x) z]
  apply integral_congr_ae
  filter_upwards with x
  rw [angle,smul_smul,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem real_angle (a : ℂ) (t z : ℝ) :
    (⟪a,angle t z • a⟫ : ℂ).re = ‖a‖^2 * cos (2*π*t*z) := by
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  change (angle t z * (↑‖a‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,angle,Complex.exp_ofReal_mul_I_re]
  ring

end Ruler170.Spectral
#print axioms Ruler170.Spectral.inner_hat
