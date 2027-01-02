module

public import Ruler170.ToeplitzMatrix

/-!
# A closed sine expression with its removable singularity

The angular cutoff is 2π times the cutoff in cycles. At zero the
sinc expression takes its continuous value.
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

def s₀ : ℝ := √0.0000163
def Ω : ℝ := 2*π*cutoff
def c : ℝ := 1/2 - κ
def S (z : ℝ) := Ω * Real.sinc (Ω*z)
def ray (z u : ℝ) := cos (Spectral.scale u*z)
def eval (f : ℝ → ℝ) := ∫ u in -cutoff..cutoff, f u

theorem omega : Ω = √0.95 / s₀ := by
  have E := pi_pos
  unfold Ω cutoff s₀
  field_simp

theorem omega_pos : 0 < Ω := by have := cut_pos; unfold Ω; positivity

theorem center : S 0 = Ω := by simp [S]

theorem off {z : ℝ} (p : z ≠ 0) : S z = sin (Ω*z) / z := by
  have E := omega_pos
  rw [S,Real.sinc_of_ne_zero (mul_ne_zero E.ne' p)]
  field_simp

theorem continuous_ray (z : ℝ) : Continuous (ray z) := by
  unfold ray Spectral.scale
  fun_prop

theorem beam (z : ℝ) : eval (ray z) = S z/π := by
  have P := pi_pos
  by_cases e : z = 0
  · rw [e,center]
    simp only [eval,ray,mul_zero,cos_zero,intervalIntegral.integral_const,smul_eq_mul,Ω]
    field_simp
    ring
  have H : ray z = fun u ↦ cos (2*π*z*u) := by
    funext u
    rw [ray,Spectral.scale,mul_right_comm]
  rw [eval,H,intervalIntegral.integral_comp_mul_left cos (show 2*π*z ≠ 0 by positivity),
    integral_cos,smul_eq_mul,mul_neg,sin_neg,off e,Ω,mul_right_comm (2*π) z cutoff]
  field_simp
  ring

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.beam
