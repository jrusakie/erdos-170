module

public import Ruler170.SpectralPlan
public import Ruler170.PairLoss

/-!
# From two components to a single spectral distribution

The two functions include the square roots of their weights. A missing
component can be filled with zero. The estimate for the pair operator
is used only on the absolute values, before summation.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Borel

def autocorr (f : ℝ → ℝ) (z : ℝ) := ∫ t, f t*f (t+z)
def tested (f : ℝ → ℝ) (z : ℝ) := exp (-2*z) * autocorr (fun t ↦ |f t|) z

theorem absolute (f : ℝ → ℝ) (z : ℝ) :
    |autocorr f z| ≤ autocorr (fun t ↦ |f t|) z := by
  simpa only [autocorr,abs_mul] using
    (abs_integral_le_integral_abs (μ := volume) (f := fun t ↦ f t*f (t+z)))

theorem tested_int {f : ℝ → ℝ} (h : Regular f) (p : Good f) (b : ℝ) :
    Integrable (tested f) (Split.base b) := by
  obtain ⟨C,c⟩ := p.bdd
  have em : StronglyMeasurable (fun z : ℝ × ℝ ↦ |f z.2| * |f (z.2+z.1)|) :=
    ((p.meas.comp measurable_snd).abs.mul
      (p.meas.comp (measurable_snd.add measurable_fst)).abs).stronglyMeasurable
  refine Integrable.mono' (integrable_const (exp (-2*b)* (∫ t, |f t| * C)))
    ((by fun_prop : Measurable (fun z : ℝ ↦ exp (-2*z))).mul
      em.integral_prod_right'.measurable).aestronglyMeasurable ?_
  have X : ∀ᵐ z ∂Split.base b, z ∈ Icc b 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [X] with z hz
  rw [Real.norm_eq_abs,tested,abs_mul,abs_of_pos (exp_pos _)]
  refine mul_le_mul (exp_le_exp.mpr (by linarith only [hz.1])) ?_ (abs_nonneg _) (exp_pos _).le
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (h.first.abs.mul_const C) (ae_of_all _ fun t ↦ by
    rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_abs]
    exact mul_le_mul_of_nonneg_left (c (t+z)) (abs_nonneg _))

abbrev Signals := Fin 2 → ℝ → ℝ

structure Samples (σ : Measure ℝ) (F : Signals) : Prop where
  good : ∀ i, Good (F i)
  regular : ∀ i, Regular (F i)
  corr : ∀ z, wave σ z = ∑ i, autocorr (F i) z

variable {F : Signals} {σ : Measure ℝ} [IsFiniteMeasure σ]

theorem wave_zero (σ : Measure ℝ) [IsFiniteMeasure σ] :
    wave σ 0 = σ.real univ := by
  simp only [wave,Harmonic.score,mul_zero,cos_zero,integral_const,smul_eq_mul,mul_one]

theorem Samples.sum (h : Samples σ F) : ∑ i, weight (F i) = σ.real univ := by
  rw [← wave_zero σ,h.corr]
  simp only [weight,autocorr,add_zero,pow_two]

theorem Samples.charge_le (h : Samples σ F) (b : ℝ) :
    charge b σ ≤ ∑ i, ∫ z, tested (F i) z ∂Split.base b := by
  have I (i : Fin 2) (_ : i ∈ Finset.univ) := tested_int (h.regular i) (h.good i) b
  rw [← integral_finsetSum _ I]
  apply integral_mono (damp_int b σ).abs (integrable_finsetSum _ I)
  intro z
  change |damp σ z| ≤ ∑ i, tested (F i) z
  simp only [damp,h.corr,tested,abs_mul,abs_of_pos (exp_pos _),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ ↦ absolute _ _))) (exp_pos _).le

theorem Samples.price {G : Grid} (v : G.Valid) (h : Samples σ F) {b : ℝ}
    (m : ∀ i, (∫ z, tested (F i) z ∂Split.base b) ≤ G.upper (fun x ↦ |F i x|)) :
    charge b σ ≤ radius*σ.real univ := by
  rw [← h.sum,Finset.mul_sum]
  refine (h.charge_le b).trans (Finset.sum_le_sum fun i _ ↦ (m i).trans ?_)
  rw [show radius = 0.150900 by norm_num [radius]]
  simpa only [weight,sq_abs] using v.pair_bound (h.regular i).abs

end Ruler170.Spectral
#print axioms Ruler170.Spectral.Samples.price
