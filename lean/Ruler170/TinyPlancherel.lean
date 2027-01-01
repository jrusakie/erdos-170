module

public import Ruler170.TinyBandWave

/-! Plancherel para la integral de cosenos o senos en frecuencia angular. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

open FourierTransform

variable {g : ℝ → ℝ} (h : Continuous g) {j : ℕ} (a : j ≤ 1)
include h a

theorem power_image (t : ℝ) :
    Spectral.power (band j g) t = (2*π)^2*(image j g (2*π*t))^2 := by
  rw [Spectral.power,transform_eq]
  change ‖Filtration.wave _ _‖^2 = _
  have P : ‖Strip.unit j‖ = 1 := by unfold Strip.unit;split <;> simp
  rw [band_wave h a,norm_mul,P,one_mul,Complex.norm_real,norm_eq_abs,sq_abs,
    Spectral.scale,mul_pow]

theorem image_int : Integrable (fun x ↦ (image j g x)^2) := by
  have E := ((band_reg j h).power.comp_div (show 2*π ≠ 0 by positivity)).div_const ((2*π)^2)
  apply E.congr
  refine ae_of_all _ fun x ↦ ?_
  dsimp only
  rw [power_image h a,mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity),
    mul_div_cancel_left₀ _ (by positivity)]

theorem image_energy :
    π * (∫ x, (image j g x)^2) = ∫ t in (0:ℝ)..1, g t ^ 2 := by
  have E := (band_reg j h).total
  rw [band_mass j h] at E
  simp_rw [power_image h a] at E
  rw [integral_const_mul] at E
  rw [change_scale (show 0 < 2*π by positivity) (fun x ↦ (image j g x)^2)]
  linarith only [E]

theorem image_cont : Continuous (image j g) := by
  let f := fun t ↦ 𝓕 (promoted (band j g)) (t/(2*π))
  have C : Continuous f := (continuous_hat (band_int j h).ofReal).comp (continuous_id.div_const _)
  have D : image j g = fun x ↦ (f x / Strip.unit j).re / (2*π) := by
    funext x
    have H : Strip.unit j ≠ 0 := by unfold Strip.unit;split <;> simp
    rw [show f x = Filtration.wave (band j g) x by
      unfold f;rw [transform_eq,Spectral.scale,mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)];rfl,
      band_wave h a,mul_div_cancel_left₀ _ H,Complex.ofReal_re,mul_div_cancel_left₀ _ (by positivity)]
  rw [D]
  exact (Complex.continuous_re.comp (C.div_const _)).div_const _

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.power_image
#check @Ruler170.FinitePoly.Tiny.image_int
#check @Ruler170.FinitePoly.Tiny.image_energy
#check @Ruler170.FinitePoly.Tiny.image_cont
#print axioms Ruler170.FinitePoly.Tiny.power_image
#print axioms Ruler170.FinitePoly.Tiny.image_int
#print axioms Ruler170.FinitePoly.Tiny.image_energy
#print axioms Ruler170.FinitePoly.Tiny.image_cont
