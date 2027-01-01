module

public import Ruler170.TinySpectrum

/-! El cuadrado en la frecuencia da la autocorrelación en la recta, con una única minoración. -/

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

theorem band_cos {g : ℝ → ℝ} (h : Continuous g) (z : ℝ) :
    (∫ x, band 0 g x * cos (x*z)) = 2*π*cosine g z := by
  have E := band_wave h (by decide : (0:ℕ) ≤ 1) z
  rw [image_zero,Strip.unit,ite_eq_left rfl,one_mul] at E
  have P := congrArg Complex.re E
  rw [Complex.ofReal_re] at P
  refine Eq.trans ?_ P
  refine Eq.trans ?_ (integral_re (wave_int (band_int 0 h) z))
  apply integral_congr_ae
  filter_upwards with x
  change _ = (phase z x * (band 0 g x:ℂ)).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase,Complex.exp_ofReal_mul_I_re,
    cos_neg,mul_comm z x]
  ring

theorem f_power (t : ℝ) : Spectral.power f t =
    band 0 squareQ.profile (2*π*t) := by
  rw [Spectral.power,transform_eq]
  change ‖Filtration.wave f (2*π*t)‖^2 = _
  rw [wave_f,Complex.norm_real,norm_eq_abs,sq_abs,band_sq]
  have H : squareQ.profile = fun x ↦ (Q 0 x)^2 := by funext x;rw [squareQ_spec,profile_eq]
  rw [H,band_even]
  by_cases b : |2*π*t| ≤ 1
  · rw [indicator_of_mem (abs_le.mp (by rwa [abs_neg] : |-(2*π*t)| ≤ 1)),indicator_of_mem (abs_le.mp b),abs_neg]
  rw [indicator_of_notMem (fun a ↦ b (by simpa only [abs_neg] using abs_le.mpr a)),
    indicator_of_notMem (fun a ↦ b (abs_le.mpr a))]

theorem f_autocorr (z : ℝ) : autocorr f z = squareQ.image z := by
  have A := band_cos (g:=squareQ.profile) squareQ.tab.P_cont z
  rw [change_scale (show 0 < 2*π by positivity)
    (fun x ↦ band 0 squareQ.profile x * cos (x*z))] at A
  rw [← f_reg.correlation]
  simp_rw [f_power,Spectral.scale]
  exact mul_left_cancel₀ (show 2*π ≠ 0 by positivity) A

theorem f_convolution (z : ℝ) : (∫ x, f x*f (z-x)) = squareQ.image z := by
  rw [← f_autocorr,autocorr,← integral_neg_eq_self (fun x ↦ f x*f (x+z)) volume]
  simp_rw [f_even,sub_eq_neg_add]

theorem f_floor {z : ℝ} (h : 0 ≤ z) :
    4 ≤ squareQ.image z * max 40 (z^2) * max (358^2) (z^2) := by
  by_cases H : z ≤ 110
  · have K := square_inside h H
    have D : 0 ≤ squareQ.image z := nonneg_of_mul_nonneg_right
      ((by norm_num : (0:ℝ) ≤ 0.0001).trans K) (by positivity)
    have F := mul_le_mul_of_nonneg_right (show 40+z^2 ≤ 2*max 40 (z^2) by
      linarith only [le_max_left (40:ℝ) (z^2),le_max_right (40:ℝ) (z^2)]) D
    have P := mul_le_mul_of_nonneg_left (le_max_left ((358:ℝ)^2) (z^2))
      (show 0 ≤ squareQ.image z * max 40 (z^2) by positivity)
    linarith only [K,F,P]
  have P := lt_of_not_ge H
  have U : 0 < z := by linarith
  have K := square_far P.le
  have Q : 0 ≤ squareQ.image z := (by positivity : 0 ≤ 4/z^4).trans K
  calc
    _ ≤ squareQ.image z * z^2 * z^2 := by linarith only [(div_le_iff₀ (by positivity : 0 < z^4)).mp K]
    _ ≤ _ := by gcongr <;> exact le_max_right _ _

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.f_autocorr
#check @Ruler170.FinitePoly.Tiny.f_convolution
#check @Ruler170.FinitePoly.Tiny.f_floor
#print axioms Ruler170.FinitePoly.Tiny.f_autocorr
#print axioms Ruler170.FinitePoly.Tiny.f_convolution
#print axioms Ruler170.FinitePoly.Tiny.f_floor
