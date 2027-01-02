module

public import Ruler170.PriceRoom

/-! Jensen y traslado sobre el intervalo fijo para una ley boreliana. -/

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

theorem jensen {J : Measure ℝ} [IsFiniteMeasure J] (h : J.real univ = 1)
    (f : Test) (x : ℝ) :
    (mean J f).val x ^ 2 ≤ ∫ z, f.val (x-z)^2 ∂J := by
  let c := ∫ z, f.val (x-z) ∂J
  obtain ⟨C,H⟩ := (Borel.good f).bdd
  have i : Integrable (fun z ↦ f.val (x-z)^2) J := by
    refine Integrable.mono' (integrable_const (C^2))
      (((Borel.good f).meas.comp (measurable_const.sub measurable_id)).pow_const
        2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (H _) 2
  have m : (∫ z, 2*c*f.val (x-z) ∂J) ≤ ∫ z, f.val (x-z)^2 + c^2 ∂J := by
    refine integral_mono ((mean_int J f x).const_mul _) (i.add (integrable_const _)) fun z ↦ ?_
    change 2*c*f.val (x-z) ≤ f.val (x-z)^2 + c^2
    linarith only [sq_nonneg (f.val (x-z)-c)]
  rw [integral_const_mul,integral_add i (integrable_const _),integral_const,
    smul_eq_mul,h,one_mul] at m
  rw [mean_apply]
  unfold c at m
  linarith only [m]

theorem joint_flux (J : Measure ℝ) [IsFiniteMeasure J] (f : Test) (w : ℝ) :
    Integrable (Function.uncurry (fun x z ↦ f.val (x-z)^2 * exp (w*x)))
      ((volume.restrict (Ioc (0.05:ℝ) 1.11)).prod J) := by
  obtain ⟨C,H⟩ := (Borel.good f).bdd
  have u : IntegrableOn (fun x ↦ exp (w*x)) (Ioc (0.05:ℝ) 1.11) :=
    (show Continuous (fun x ↦ exp (w*x)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (Integrable.comp_fst u J).bdd_mul (c := C^2)
    (((Borel.good f).meas.comp (measurable_fst.sub measurable_snd)).pow_const
      2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (H _) 2

theorem shift_flux (f : Test) (w : ℝ) {z : ℝ} (h : z ∈ Ioo (-(1/20:ℝ)) (1/20)) :
    (∫ x in Ioc (0.05:ℝ) 1.11, f.val (x-z)^2 * exp (w*x)) ≤
      exp (w*z) * flux f w 1.16 := by
  have l : 0 ≤ 0.05-z := by linarith only [h.2]
  have r : 1.11-z ≤ 1.16 := by linarith only [h.1]
  have a : flux f w (1.11-z) - flux f w (0.05-z) ≤ flux f w 1.16 := by
    have e := flux_mono f w l
    rw [flux_zero] at e
    exact (sub_le_self _ e).trans (flux_mono f w r)
  apply le_trans _ (mul_le_mul_of_nonneg_left a (exp_pos (w*z)).le)
  rw [flux_sub,← intervalIntegral.integral_comp_sub_right
    (fun x ↦ f.val x ^ 2 * exp (w*x)) (a := 0.05) (b := 1.11) z,
    intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1.11),← integral_const_mul]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [show w*x = w*z+w*(x-z) by ring,exp_add]
  ring

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.jensen
#check @Wide.joint_flux
#check @Wide.shift_flux
#print axioms Wide.jensen
#print axioms Wide.joint_flux
#print axioms Wide.shift_flux
