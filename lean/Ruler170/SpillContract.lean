module

public import Ruler170.SpillTilt

/-! Cota cuadrática después del filtro inclinado, sin norma puntual de los factores. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

variable {f : ℝ → ℝ} (h : Signal f)
include h in
theorem auto_continuous : Continuous (autocorr f) := by
  let F (z t : ℝ) := Spectral.power f t * cos (Spectral.scale t*z)
  have E : autocorr f = fun z ↦ ∫ t, F z t := funext fun z ↦ (h.regular.correlation z).symm
  rw [E]
  apply continuous_of_dominated (bound := Spectral.power f)
  · intro z
    exact h.regular.power.aestronglyMeasurable.mul
      (show Continuous (fun t ↦ cos (Spectral.scale t*z)) by unfold Spectral.scale; fun_prop).aestronglyMeasurable
  · intro z
    filter_upwards with t
    unfold F
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Spectral.power f t from sq_nonneg _),
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _)
  · exact h.regular.power
  filter_upwards with t
  unfold F
  fun_prop

include h in
theorem auto_top (z : ℝ) : autocorr f z ≤ Spectral.weight f := by
  rw [← h.regular.correlation,← h.regular.total]
  have i : Integrable (fun t ↦ Spectral.power f t * cos (Spectral.scale t*z)) :=
    h.regular.power.mul_bdd (c := 1) (by unfold Spectral.scale; fun_prop)
      (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (abs_cos_le_one _))
  exact integral_mono i h.regular.power fun _ ↦ mul_le_of_le_one_right (sq_nonneg _) (cos_le_one _)

theorem compact_int {k : Tilt} {g : ℝ → ℝ} (a : Continuous g) :
    Integrable g k.H := by
  have E : IntegrableOn g (Icc (-0.11:ℝ) 0.11) k.H := a.integrableOn_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem k.support] at E

theorem at_zero (g : ℝ → ℝ) : autocorr g 0 = Spectral.weight g := by
  simp only [autocorr,add_zero,Spectral.weight,pow_two]

include h in
theorem contract {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k) :
    Shares.power (products p.T f) ≤ 1.001 * Spectral.weight f := by
  have C := auto_continuous h
  have e := p.match_H.correlation h C 0
  simp only [zero_add,at_zero] at e
  rw [Shares.power,← e]
  have R : Continuous fun y : ℝ ↦ exp (-2*y) := by fun_prop
  refine (integral_mono (compact_int (R.mul C))
    (compact_int (R.mul (show Continuous (fun _ : ℝ ↦ Spectral.weight f) from continuous_const))) ?_).trans ?_
  · intro z
    exact mul_le_mul_of_nonneg_left (auto_top h z) (exp_pos _).le
  simp only [Pi.mul_apply,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (tilted_cap p ev L) ((dot_nonneg _).trans_eq (square f))

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.auto_continuous
#check @Wide.auto_top
#check @Wide.contract
#print axioms Wide.auto_continuous
#print axioms Wide.auto_top
#print axioms Wide.contract
