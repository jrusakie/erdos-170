module

public import Ruler170.ToeplitzSine

/-!
# Exact modes of the multiplier and of its square
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Spectral Ruler170.Shares
open FourierTransform
open scoped ComplexInnerProductSpace

namespace Band

theorem inside {t : ℝ} (p : t ∈ Icc (-cutoff) cutoff) :
    band t = c + 1/2 * ray (2*s₀) t := by
  have H := (le_div_iff₀' (by positivity : 0 < √0.0000163 * (2*π))).mp (abs_le.mpr p)
  rw [band,flat,span_eq,min_eq_left H,c,ray,s₀]
  have e : √0.0000163 * (2*π) * |t| = |√0.0000163 * Spectral.scale t| := by
    rw [Spectral.scale,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
      abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  rw [e,Real.cos_abs,show Spectral.scale t*(2*√0.0000163) =
    2*(√0.0000163*Spectral.scale t) by ring,cos_two_mul]
  ring

theorem squared {t : ℝ} (p : t ∈ Icc (-cutoff) cutoff) :
    band t^2 = (c^2+1/8) + c * ray (2*s₀) t + 1/8 * ray (4*s₀) t := by
  rw [inside p,ray,ray,show Spectral.scale t*(4*s₀) = 2*(Spectral.scale t*(2*s₀)) by ring,
    cos_two_mul]
  ring

theorem product (y z t : ℝ) :
    ray y t * ray z t = (ray (z-y) t + ray (z+y) t) / 2 := by
  unfold ray
  rw [mul_sub,mul_add,cos_sub,cos_add]
  ring

theorem pair (y z : ℝ) : eval (fun t ↦ ray y t * ray z t) = (S (z-y) + S (z+y))/(2*π) := by
  simp_rw [product]
  unfold eval
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    ((continuous_ray _).intervalIntegrable _ _) ((continuous_ray _).intervalIntegrable _ _)]
  change (eval (ray (z-y)) + eval (ray (z+y)))/2 = _
  rw [beam,beam]
  have p := pi_pos
  field_simp

theorem window {f g : ℝ → ℝ} (u : ∀ t, cutoff ≤ |t| → f t = 0)
    (e : ∀ t ∈ Icc (-cutoff) cutoff, f t = g t) : (∫ t, f t) = eval g := by
  rw [eval,intervalIntegral.integral_of_le (neg_le_self cut_pos.le),
    ← integral_Icc_eq_integral_Ioc,← setIntegral_congr_fun measurableSet_Icc e]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x h ↦ u x
    (le_of_not_gt (fun z ↦ h (abs_le.mp z.le)))

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.squared
