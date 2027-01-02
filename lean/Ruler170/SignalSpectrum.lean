module

public import Ruler170.InnerTransform
public import Ruler170.KernelCells

/-! # The cosine representation of real autocorrelation -/

@[expose] public section
open Real MeasureTheory FourierTransform
open scoped ComplexInnerProductSpace
noncomputable section

namespace Ruler170.Spectral

def promoted (f : ℝ → ℝ) (x : ℝ) : ℂ := f x
def power (f : ℝ → ℝ) (t : ℝ) := ‖𝓕 (promoted f) t‖^2
def scale (t : ℝ) := 2*π*t

variable {f : ℝ → ℝ}

theorem Regular.promote (h : Regular f) : MemLp (promoted f) 2 := by
  apply (memLp_two_iff_integrable_sq_norm h.first.ofReal.aestronglyMeasurable).mpr
  simpa only [promoted,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h.second

theorem Regular.power (h : Regular f) : Integrable (Spectral.power f) :=
  square_hat h.first.ofReal h.promote

theorem Regular.shift (h : Regular f) (z : ℝ) : Regular (fun t ↦ f (t+z)) :=
  ⟨h.first.comp_add_right z,h.second.comp_add_right z⟩

theorem Regular.correlation (h : Regular f) (z : ℝ) :
    (∫ t, Spectral.power f t * cos (scale t*z)) = autocorr f z := by
  have E := inner_hat h.first.ofReal h.promote (h.shift z).first.ofReal (h.shift z).promote
  calc
    _ = ∫ t, (⟪𝓕 (promoted f) t,𝓕 (promoted (fun x ↦ f (x+z))) t⟫ : ℂ).re := by
      apply integral_congr_ae
      filter_upwards with t
      have A : promoted (fun x ↦ f (x+z)) = fun x ↦ promoted f (x+z) := rfl
      rw [A,shift_hat,real_angle]
      rfl
    _ = _ := by
      refine E.trans ?_
      apply integral_congr_ae
      filter_upwards with t
      simp [mul_comm]

theorem Regular.total (h : Regular f) : (∫ t, Spectral.power f t) = weight f := by
  simpa only [autocorr,mul_zero,cos_zero,mul_one,add_zero,weight,pow_two] using h.correlation 0

def strength (F : Signals) (t : ℝ) := ∑ i, power (F i) t

theorem strength_int {F : Signals} (h : ∀ i, Regular (F i)) : Integrable (strength F) :=
  integrable_finsetSum _ (fun i _ ↦ (h i).power)

theorem strength_nonneg (F : Signals) (t : ℝ) : 0 ≤ strength F t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Ruler170.Spectral
#print axioms Ruler170.Spectral.Regular.correlation
