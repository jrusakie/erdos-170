module

public import Ruler170.LawStep

/-! Los dos primeros momentos absolutos del error del escalón. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

theorem strip_integrable (z : ℝ) : Integrable (strip z) :=
  (integrableOn_const (measure_Ico_lt_top (μ := volume) (a := -|z|) (b := |z|)).ne).integrable_indicator
    measurableSet_Ico

theorem strip_point (z x : ℝ) :
    |x| * strip z x = |z| * strip z x - tent 0 z x := by
  rw [tent,sub_zero]
  by_cases h : x ∈ Ico (-|z|) |z|
  · rw [strip,indicator_of_mem h,max_eq_left (sub_nonneg.mpr (abs_le.mpr ⟨h.1,h.2.le⟩))]
    ring
  have E : |z| ≤ |x| := le_of_not_gt fun q ↦ h ⟨(abs_lt.mp q).1.le,(abs_lt.mp q).2⟩
  rw [strip,indicator_of_notMem h,max_eq_right (sub_nonpos.mpr E)]
  ring

theorem strip_first (z : ℝ) : (∫ x, |x| * strip z x) = z^2 := by
  simp_rw [strip_point]
  rw [integral_sub ((strip_integrable z).const_mul _) (Wide.Kink.integrable _ _),
    integral_const_mul,strip_area,area]
  linarith only [sq_abs z]

theorem strip_meas : Measurable (fun z : ℝ × ℝ ↦ strip z.2 z.1) := by
  change Measurable (({z : ℝ × ℝ | -|z.2| ≤ z.1 ∧ z.1 < |z.2|}).indicator (fun _ ↦ (1:ℝ)))
  exact measurable_const.indicator ((measurableSet_le measurable_snd.abs.neg measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd.abs))

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem strip_both : Integrable (fun z : ℝ × ℝ ↦ strip z.2 z.1) (volume.prod u.law) := by
  refine (integrable_prod_iff' strip_meas.aestronglyMeasurable).mpr
    ⟨ae_of_all _ strip_integrable,?_⟩
  change Integrable (fun z ↦ ∫ x, ‖strip z x‖) u.law
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (strip_nn _ _),strip_area]
  exact Gap.law_int d (by fun_prop)

theorem weight_both : Integrable (fun z : ℝ × ℝ ↦ |z.1| * strip z.2 z.1) (volume.prod u.law) := by
  have m := measurable_fst.abs.mul strip_meas
  refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z ↦ ?_,?_⟩
  · change Integrable (fun x ↦ |x| * strip z x)
    simp_rw [strip_point]
    exact ((strip_integrable z).const_mul _).sub (Wide.Kink.integrable _ _)
  change Integrable (fun z ↦ ∫ x, ‖|x| * strip z x‖) u.law
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (strip_nn _ _)),strip_first]
  exact Gap.law_int d (by fun_prop)

theorem impulse_integral : (∫ x, |(impulse u).val x|) ≤ √(2*u.V) := by
  have E := integral_integral_swap (f := fun x z ↦ strip z x) (strip_both d)
  simp_rw [← abs_impulse d,strip_area] at E
  rw [integral_const_mul,integral_const_mul] at E
  linarith only [E,Gap.law_abs d]

theorem impulse_first : (∫ x, |x| * |(impulse u).val x|) = u.V := by
  have E := integral_integral_swap (f := fun x z ↦ |x| * strip z x) (weight_both d)
  simp_rw [strip_first,integral_const_mul,← abs_impulse d,mul_left_comm _ (2:ℝ)] at E
  rw [integral_const_mul,d.moment] at E
  linarith only [E]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.strip_first
#check @Law.strip_both
#check @Law.weight_both
#check @Law.impulse_integral
#check @Law.impulse_first
#print axioms Law.strip_first
#print axioms Law.strip_both
#print axioms Law.weight_both
#print axioms Law.impulse_integral
#print axioms Law.impulse_first
