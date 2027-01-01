module

public import Ruler170.TinyPlancherel

/-! Inversión con la escala angular, sin hipótesis de continuidad en otros puntos. -/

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

theorem unscale (f : ℝ → ℂ) :
    (∫ x, f x) = ((2*π:ℝ):ℂ) * ∫ t, f (2*π*t) := by
  have P : 0 < 2*π := by positivity
  rw [Measure.integral_comp_mul_left f,Complex.real_smul,abs_of_pos (inv_pos.mpr P),
    ← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ P.ne',Complex.ofReal_one,one_mul]

theorem invert {g : ℝ → ℝ} (h : Continuous g) {j : ℕ} (a : j ≤ 1) {f : ℝ → ℝ}
    (m : Integrable f) (q : image j g = f) {t : ℝ} (c : ContinuousAt (band j g) (-t)) :
    Strip.unit j * Filtration.wave f t = (band j g (-t):ℂ) := by
  have E (u : ℝ) : 𝓕 (promoted (band j g)) u = Strip.unit j*((2*π*f (2*π*u):ℝ):ℂ) := by
    rw [transform_eq]
    change Filtration.wave _ _ = _
    rw [band_wave h a,q,Spectral.scale]
  have F : Integrable (𝓕 (promoted (band j g))) := by
    simp_rw [show 𝓕 (promoted (band j g)) = _ from funext E]
    exact ((m.comp_mul_left' (show 2*π ≠ 0 by positivity)).const_mul (2*π)).ofReal.const_mul _
  have B : Integrable (promoted (band j g)) := (band_int j h).ofReal
  have C : ContinuousAt (promoted (band j g)) (-t) := Complex.continuous_ofReal.continuousAt.comp c
  have A := B.fourierInv_fourier_eq F C
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,fourier_real_eq_integral_exp_smul] at A
  refine Eq.trans ?_ A
  rw [Filtration.wave,unscale,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [E,smul_eq_mul,phase,show -(t*(2*π*u)) = -2*π*u*t by ring]
  push_cast
  ring

theorem band_cont {g : ℝ → ℝ} (h : Continuous g) (e : g 1 = 0) : Continuous (band 0 g) := by
  rw [band_even]
  refine continuous_indicator ?_ (h.comp continuous_abs).continuousOn
  intro x hx
  rw [frontier_Icc (by norm_num : (-1:ℝ) ≤ 1)] at hx
  rcases hx with rfl|hx
  · simpa using e
  have K : x = 1 := hx
  simpa [K] using e

theorem band_away (j : ℕ) (g : ℝ → ℝ) {t : ℝ} (h : 1 < t) :
    ContinuousAt (band j g) (-t) := by
  refine (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (by linarith : -t < -1)] with x hx
  exact band_off j g (lt_of_lt_of_le (by linarith : 1 < -x) (neg_le_abs x))

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.invert
#check @Ruler170.FinitePoly.Tiny.band_cont
#check @Ruler170.FinitePoly.Tiny.band_away
#print axioms Ruler170.FinitePoly.Tiny.invert
#print axioms Ruler170.FinitePoly.Tiny.band_cont
#print axioms Ruler170.FinitePoly.Tiny.band_away
