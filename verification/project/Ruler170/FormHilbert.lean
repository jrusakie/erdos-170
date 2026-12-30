module

public import Ruler170.FormArray

/-!
# A scalar square integral controls the error of the operator

Use the square on the full padded mesh. No uniform error of the
kernel at its moving jumps is required.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
def box := mesh ×ˢ mesh

theorem box_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
theorem box_finite : plane box ≠ ⊤ := by
  have E : IsCompact box := isCompact_Icc.prod isCompact_Icc
  unfold plane
  exact E.measure_ne_top

theorem schwarz_integral {ι : Type} [MeasurableSpace ι] {μ : Measure ι} {f g : ι → ℝ}
    (a : Integrable (fun x ↦ f x^2) μ) (b : Integrable (fun x ↦ g x^2) μ)
    (c : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ x, g x^2 ∂μ) := by
  apply scalar_sq (integral_nonneg (fun _ ↦ sq_nonneg _))
  intro t
  rw [← integral_mul_const,show (2:ℝ)*(∫ x, f x*g x ∂μ)*t =
    (2*t)*(∫ x, f x*g x ∂μ) by ring,← integral_const_mul,
    ← integral_sub (a.mul_const _) (c.const_mul _),
    ← integral_add (show Integrable (fun x ↦ f x^2*t^2 - 2*t*(f x*g x)) μ from
      (a.mul_const _).sub (c.const_mul _)) b]
  exact integral_nonneg fun x ↦ by
    change 0 ≤ f x ^ 2 * t ^ 2 - 2*t*(f x*g x) + g x ^ 2
    linarith only [sq_nonneg (f x*t-g x)]

namespace Array2
variable (U : Array2) {f : ℝ → ℝ}

def hs := ∫ z in box, U.val z.1 z.2 ^ 2 ∂plane

theorem hs_int :
    IntegrableOn (fun z : ℝ × ℝ ↦ U.val z.1 z.2 ^ 2) box plane := by
  obtain ⟨C,c⟩ := U.bound
  have E : IntegrableOn (fun _ ↦ C ^ 2) box plane := integrableOn_const box_finite
  refine Integrable.mono' E (U.meas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (c z.1 z.2) 2

def masked := box.indicator (Function.uncurry U.val)

theorem masked_int : Integrable (fun z ↦ U.masked z^2) plane := by
  have e : (fun z ↦ U.masked z^2) =
      box.indicator (fun z : ℝ × ℝ ↦ U.val z.1 z.2 ^ 2) := by
    funext z
    by_cases h : z ∈ box <;> simp [masked,h,Function.uncurry]
  rw [e]
  exact U.hs_int.integrable_indicator box_meas

theorem masked_sq : (∫ z, U.masked z^2 ∂plane) = U.hs := by
  rw [hs,← integral_indicator box_meas]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ box <;> simp [masked,h,Function.uncurry]

theorem on_mesh (a : Frame f) :
    (fun z ↦ f z.1 * f z.2 * U.masked z) =
      (fun z : ℝ × ℝ ↦ f z.1 * f z.2 * U.val z.1 z.2) := by
  funext z
  by_cases h : z ∈ box
  · rw [masked,indicator_of_mem h]; rfl
  by_cases b : z.1 ∈ mesh
  · have c : z.2 ∉ mesh := fun e ↦ h ⟨b,e⟩
    simp [a.off _ c]
  simp [a.off _ b]

end Array2
end Ruler170.Forms
#print axioms Ruler170.Forms.schwarz_integral
