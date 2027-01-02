module

public import Ruler170.ShareIntegrals

/-!
# Translation and reflection through the two smoothing operations

The reflection rule requires an even measure. The remaining rules
are valid for arbitrary finite positive measures.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

namespace Means
variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f g : Test) (c : ℝ)

theorem add : mean μ (f+g) = mean μ f + mean μ g := (slice _).map_add (rev f) (rev g)
theorem sub : mean μ (f-g) = mean μ f - mean μ g :=
  _root_.map_sub (slice (lift μ)) (rev f) (rev g)
theorem smul : mean μ (c • f) = c • mean μ f := (slice _).map_smul c (rev f)

theorem translate : mean μ (shift c f) = shift c (mean μ f) := by
  apply Subtype.ext
  funext t
  change _ = (mean μ f).val (t-c)
  rw [mean_apply,mean_apply]
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg f.val (sub_right_comm t z c)

theorem reflect (e : μ.map Neg.neg = μ) : mean μ (rev f) = rev (mean μ f) := by
  apply Subtype.ext
  funext t
  have E := integral_map (μ := μ) measurable_neg.aemeasurable
    ((good f).meas.comp (measurable_const.sub measurable_id) :
      Measurable fun z ↦ f.val (-t-z)).aestronglyMeasurable
  rw [e] at E
  simp only [Function.comp_apply] at E
  change _ = (mean μ f).val (-t)
  rw [mean_apply,mean_apply,E]
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg f.val (show -(t-z) = -t- -z by ring)

theorem exchange : mean μ (mean ν f) = mean ν (mean μ f) := by
  apply Subtype.ext
  funext t
  have I : Integrable (Function.uncurry (fun r z ↦ f.val (t-r-z))) (μ.prod ν) := by
    obtain ⟨C,c⟩ := (good f).bdd
    exact Integrable.mono' (integrable_const C) ((good f).meas.comp
      ((measurable_const.sub measurable_fst).sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (c _))
  simp only [mean_apply]
  rw [integral_integral_swap I]
  apply integral_congr_ae
  filter_upwards with z
  exact integral_congr_ae (ae_of_all _ fun r ↦ congrArg f.val (sub_right_comm t r z))

theorem constant [IsProbabilityMeasure μ] : mean μ (fixed c) = fixed c := by
  apply Subtype.ext
  funext t
  rw [mean_apply]
  change (∫ _ : ℝ, c ∂μ) = c
  simp

end Means
end Ruler170.Shares
#print axioms Ruler170.Shares.Means.exchange
