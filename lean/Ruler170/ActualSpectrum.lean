module

public import Ruler170.SignalSpectrum
public import Ruler170.Densities

/-!
# Construct the finite positive spectral measure

The frequency conversion is performed by pushforward. This retains
the normalization of the measure, including at the origin.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Borel

def distribution (F : Signals) := (plus (strength F)).map scale

variable {F : Signals} (h : ∀ i, Regular (F i))

include h

theorem finite_distribution : IsFiniteMeasure (distribution F) := by
  have I := finite (strength_int h)
  exact Measure.isFiniteMeasure_map _ _

theorem spectral_integral {g : ℝ → ℝ} (p : Measurable g) :
    (∫ x, g x ∂distribution F) = ∫ t, strength F t * g (scale t) := by
  rw [distribution,integral_map (by unfold scale; fun_prop) p.aestronglyMeasurable,
    plus,integral_withDensity_eq_integral_toReal_smul₀ (strength_int h).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul,ENNReal.toReal_ofReal (strength_nonneg _ _)]

theorem spectral_wave (z : ℝ) :
    wave (distribution F) z = ∑ i, autocorr (F i) z := by
  rw [wave,spectral_integral h (by unfold Harmonic.score; fun_prop)]
  have I (i : Fin 2) (_ : i ∈ Finset.univ) :
      Integrable (fun t ↦ power (F i) t * cos (scale t*z)) :=
    (h i).power.mul_bdd (c := 1) (by unfold scale; fun_prop)
      (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (abs_cos_le_one _))
  simp only [strength,Finset.sum_mul,Harmonic.score]
  rw [integral_finsetSum _ I]
  exact Finset.sum_congr rfl fun i _ ↦ (h i).correlation z

theorem canonical (p : ∀ i, Good (F i)) : Samples (distribution F) F :=
  ⟨p,h,spectral_wave h⟩

theorem spectral_loss {v a budget : ℝ} {D : ℝ → ℝ} (d : Regular D)
    (bound : weight D ≤ 0.8827797) (hb : 0 ≤ budget)
    (pay : ∀ t, a * (strength F t * deficit v (scale t)) ≤
      budget / 0.8827797 * power D t) :
    a * loss v (distribution F) ≤ budget := by
  have G : Good (deficit v) := (flat_good v).sub (base_good v)
  have I : Integrable (fun t ↦ strength F t * deficit v (scale t)) := by
    obtain ⟨c,hc⟩ := G.bdd
    exact (strength_int h).mul_bdd (c := c) (G.meas.comp
      (by unfold scale; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (hc _))
  rw [loss,spectral_integral h G.meas,← integral_const_mul]
  refine (integral_mono (I.const_mul a) (d.power.const_mul _) pay).trans ?_
  rw [integral_const_mul,d.total]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left bound hb

end Ruler170.Spectral
#print axioms Ruler170.Spectral.canonical
#print axioms Ruler170.Spectral.spectral_loss
