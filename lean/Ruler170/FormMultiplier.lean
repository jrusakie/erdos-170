module

public import Ruler170.FormKernel

/-!
# Compact frequency multiplier

Frequency here is measured in cycles. The factor 2π in scale
converts the interval to the angular frequency convention.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def κ : ℝ := cos (√0.95)^2
def cutoff : ℝ := √0.95 / (√0.0000163 * (2*π))
def band (t : ℝ) := flat 0.0000163 (Spectral.scale t) - κ

theorem cut_pos : 0 < cutoff := by unfold cutoff; positivity

theorem span_eq (t : ℝ) :
    span 0.0000163 (Spectral.scale t) = √0.0000163 * (2*π) * |t| := by
  rw [span,Spectral.scale,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  ring

theorem band_nonneg (t : ℝ) : 0 ≤ band t := by
  have E : √(0.95:ℝ) ≤ π/2 := by
    have H : √(0.95:ℝ) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith only [H,pi_gt_three]
  rw [band,κ,flat,sub_nonneg]
  have C := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [sqrt_nonneg (0.95:ℝ),pi_pos]) E
  exact pow_le_pow_left₀ C (cos_le_cos_of_nonneg_of_le_pi
    (by unfold span; positivity) (E.trans (half_le_self pi_pos.le)) (min_le_right _ _)) _

theorem band_off (t : ℝ) (h : cutoff ≤ |t|) : band t = 0 := by
  have E := (div_le_iff₀' (by positivity : 0 < √0.0000163 * (2*π))).mp h
  rw [band,flat,span_eq,min_eq_right E,κ,sub_self]

theorem band_cont : Continuous band := by
  unfold band flat span Spectral.scale
  fun_prop

theorem band_int : Integrable band := by
  have E : Function.support band ⊆ Icc (-cutoff) cutoff := by
    intro x h
    exact abs_le.mp (le_of_not_gt (fun e ↦ h (band_off x e.le)))
  exact (integrableOn_iff_integrable_of_support_subset E).mp band_cont.integrableOn_Icc

def kernelB : Kernel where
  val x y := ∫ t, band t * cos (Spectral.scale t*(x-y))
  meas := by
    have H : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ ↦
        band z.2 * cos (Spectral.scale z.2 * (z.1.1 - z.1.2))) := by
      unfold Spectral.scale
      exact Continuous.stronglyMeasurable (by have := band_cont; fun_prop)
    exact H.integral_prod_right'.measurable
  bound := by
    refine ⟨∫ t, |band t|,fun x y ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le band_int.abs
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  even x y := by
    simp only [← neg_sub x y,mul_neg,cos_neg]

end Ruler170.Forms
#print axioms Ruler170.Forms.kernelB
