module

public import Ruler170.LawMoment

/-! Imparidad casi en todo punto antes y después de promediar con medidas incluso atómicas. -/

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

theorem ae_slide (μ : Measure ℝ) [IsFiniteMeasure μ] {P : ℝ → Prop}
    (m : MeasurableSet {x | P x}) (h : ∀ᵐ x, P x) :
    ∀ᵐ x, ∀ᵐ z ∂μ, P (x-z) := by
  refine (Measure.ae_ae_comm (p := fun x z ↦ P (x-z)) ?_).mpr ?_
  · exact (measurable_fst.sub measurable_snd) m
  exact ae_of_all _ fun z ↦ (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae h

theorem flip_spread (μ : Measure ℝ) [IsFiniteMeasure μ] (e : μ.map Neg.neg = μ)
    (f : ℝ → ℝ) (m : Measurable f) (x : ℝ) :
    spread μ f (-x) = ∫ z, f (-(x-z)) ∂μ := by
  have E := integral_map (μ := μ) measurable_neg.aemeasurable (f := fun z ↦ f (-x-z))
    (m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [e] at E
  refine E.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  change f (-x - -z) = f (-(x-z))
  rw [neg_sub_neg,neg_sub]

theorem spread_odd (μ : Measure ℝ) [IsFiniteMeasure μ] (e : μ.map Neg.neg = μ)
    {f : ℝ → ℝ} (m : Measurable f) (o : ∀ᵐ x, f (-x) = -f x) :
    ∀ᵐ x, spread μ f (-x) = -spread μ f x := by
  have E := ae_slide μ (measurableSet_eq_fun (m.comp measurable_neg) m.neg) o
  filter_upwards [E] with x hx
  rw [flip_spread μ e f m,spread,← integral_neg]
  exact integral_congr_ae hx

theorem step_neg {x : ℝ} (h : x ≠ 0) : step.val (-x) = 1-step.val x := by
  rcases h.lt_or_gt with l|l
  · simp [step,Branches.window,l.not_ge,neg_nonneg.mpr l.le]
  simp [step,Branches.window,l.le,l.not_ge]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem impulse_odd : ∀ᵐ x, (impulse u).val (-x) = -(impulse u).val x := by
  have N : ∀ᵐ x : ℝ, x ≠ 0 := volume.ae_ne _
  have E := ae_slide u.law (P := fun x ↦ x ≠ 0) (measurableSet_singleton _).compl N
  filter_upwards [E,N] with x hx nx
  have R := flip_spread u.law d.even step.val (Borel.good step).meas x
  have e : (∫ z, step.val (-(x-z)) ∂u.law) = ∫ z, 1-step.val (x-z) ∂u.law :=
    integral_congr_ae (hx.mono fun _ hz ↦ step_neg hz)
  rw [e,integral_sub (integrable_const _) (mean_int _ step x),integral_const,
    smul_eq_mul,d.mass,one_mul] at R
  rw [impulse,sub_val,sub_val,Switch.spread_eq,R,step_neg nx,spread]
  ring

theorem impulse_signal : Signal (impulse u).val := by
  refine ⟨Borel.good _,?_⟩
  have c : Function.support (impulse u).val ⊆ Icc (-0.05:ℝ) 0.05 := by
    intro x h
    exact abs_le.mp (lt_of_not_ge (fun z ↦ h (off d z))).le
  exact (integrableOn_iff_integrable_of_support_subset c).mp ((Borel.good _).integrable _)

theorem weighted_int : Integrable (fun x ↦ |x| * |(impulse u).val x|) := by
  have E := (weight_both d).integral_prod_left
  change Integrable (fun x ↦ ∫ z, |x| * strip z x ∂u.law) at E
  simp_rw [integral_const_mul,← abs_impulse d,mul_left_comm _ (2:ℝ)] at E
  exact (E.const_mul (1/2:ℝ)).congr (ae_of_all _ fun x ↦ by dsimp; ring)

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.ae_slide
#check @Law.spread_odd
#check @Law.impulse_odd
#check @Law.impulse_signal
#check @Law.weighted_int
#print axioms Law.ae_slide
#print axioms Law.spread_odd
#print axioms Law.impulse_odd
#print axioms Law.impulse_signal
#print axioms Law.weighted_int
