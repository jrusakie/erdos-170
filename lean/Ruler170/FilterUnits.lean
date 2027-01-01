module

public import Ruler170.FilterContact

/-! Cambio de unidades de una densidad sin hipótesis de signo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




def stretch (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x/r) / r
def zoom (r : ℝ) (p : Pair) : Pair := fun i ↦ stretch r (p i)

structure Support (w : ℝ) (f : ℝ → ℝ) : Prop where
  regular : Signal f
  even : ∀ t, f (-t) = f t
  off : ∀ t, t ∉ Icc (-w) w → f t = 0

variable {r : ℝ} (h : 0 < r)
include h

theorem to_shape {w : ℝ} {f : ℝ → ℝ} (s : Support w f) (q : w*r ≤ 0.055) :
    Shape (stretch r f) := by
  obtain ⟨C,c⟩ := s.regular.good.bdd
  refine ⟨⟨⟨(s.regular.good.meas.comp (measurable_id.div_const r)).div_const r,
    C/r,fun x ↦ ?_⟩,(s.regular.first.comp_div h.ne').div_const r⟩,
    fun x ↦ by simp [stretch,neg_div,s.even],fun t ht ↦ ?_⟩
  · rw [stretch,abs_div,abs_of_pos h]
    exact div_le_div_of_nonneg_right (c _) h.le
  have E : t/r ∉ Icc (-w) w := fun a ↦ ht
    ⟨by linarith only [q,(le_div_iff₀ h).mp a.1],((div_le_iff₀ h).mp a.2).trans q⟩
  rw [stretch,s.off _ E,zero_div]

theorem change_scale (g : ℝ → ℝ) :
    (∫ x, g x) = r * ∫ x, g (r*x) := by
  rw [Measure.integral_comp_mul_left g,smul_eq_mul,abs_of_pos (inv_pos.mpr h),
    ← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

theorem changed (f g : ℝ → ℝ) :
    (∫ x, stretch r f x*g x) = ∫ x, f x*g (r*x) := by
  rw [change_scale h (fun x ↦ stretch r f x*g x),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [stretch,mul_div_cancel_left₀ x h.ne']
  field_simp

theorem stretch_mass (f : ℝ → ℝ) : mass (stretch r f) = mass f := by
  simpa only [mass,mul_one] using changed h f (fun _ ↦ 1)

theorem stretch_two (f : ℝ → ℝ) : two (stretch r f) = r^2*two f := by
  rw [two,changed h f (fun x ↦ x^2),two,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

theorem stretch_four (f : ℝ → ℝ) : four (stretch r f) = r^4*four f := by
  rw [four,changed h f (fun x ↦ x^4),four,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

theorem zoom_mass (p : Pair) : squareMass (zoom r p) = squareMass p := by
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℝ ↦ z^2) (stretch_mass h (p i))

theorem zoom_two (p : Pair) : dispersion (zoom r p) = r^2*dispersion p := by
  simp only [dispersion,zoom,stretch_mass h,stretch_two h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem zoom_four (p : Pair) : fourth (zoom r p) = r^4*fourth p := by
  simp only [fourth,zoom,stretch_mass h,stretch_two h,stretch_four h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.to_shape
#check @Filtration.zoom_mass
#check @Filtration.zoom_two
#check @Filtration.zoom_four
#print axioms Filtration.to_shape
#print axioms Filtration.zoom_mass
#print axioms Filtration.zoom_two
#print axioms Filtration.zoom_four
