module

public import Ruler170.Correlation
public import MeasureGrid
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# From a profile to a feasible measure

This is a sufficient condition for the upper bound. The profile's existence
and its numerical enclosure are separate mathematical obligations.
The generic part also applies to the explicit, discontinuous polynomial
trial. It needs no equation, no dual problem and no window hypothesis.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Ruler170.Profile
variable {a b : ℝ} {h : ℝ → ℝ}

/-- The nonnegative density as used by `Measure.withDensity`. -/
def density (h : ℝ → ℝ) (x : ℝ) := ENNReal.ofReal (h x)

/-- A positive atom at zero and the absolutely continuous part. -/
def measure (a : ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  a.toNNReal • Measure.dirac 0 + volume.withDensity (density h)


/-- A nonnegative trial, with no free-boundary condition. -/
structure Trial (a : ℝ) (h : ℝ → ℝ) : Prop where
  atom : 0 ≤ a
  piece : Stationary.Piece 0 h
  nonneg : ∀ x, 0 ≤ h x

namespace Trial

private theorem dens_meas (p : Trial a h) : Measurable (density h) :=
  p.piece.meas.ennreal_ofReal

private theorem lin_mass (p : Trial a h) :
    (∫⁻ x, density h x) = ENNReal.ofReal (∫ x, h x) :=
  (ofReal_integral_eq_lintegral_ofReal p.piece.integrable (Filter.Eventually.of_forall p.nonneg)).symm

private theorem finite_dens (p : Trial a h) :
    IsFiniteMeasure (volume.withDensity (density h)) := by
  rw [isFiniteMeasure_withDensity_iff, p.lin_mass]
  exact ENNReal.ofReal_ne_top

theorem finite (p : Trial a h) : IsFiniteMeasure (measure a h) := by
  have := p.finite_dens
  unfold measure
  infer_instance

theorem support (p : Trial a h) : measure a h (Icc (0:ℝ) 1)ᶜ = 0 := by
  have hd : (volume.withDensity (density h)) (Icc (0:ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply_eq_zero p.dens_meas]
    have he : {x | density h x ≠ 0} ∩ (Icc (0:ℝ) 1)ᶜ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.1 ?_
      simp [density, p.piece.off x hx.2]
    rw [he, measure_empty]
  simp [measure, hd]

theorem mass (p : Trial a h) :
    (measure a h).real (Icc 0 1) = a + ∫ x, h x := by
  have hfull : measure a h (Icc 0 1) = measure a h univ := by
    simpa only [p.support, add_zero] using
      measure_add_measure_compl (μ := measure a h) (s := Icc 0 1) measurableSet_Icc
  rw [measureReal_def, hfull, measure, add_apply, withDensity_apply _ .univ,
    setLIntegral_univ, p.lin_mass, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg p.nonneg)]
  simp [Real.coe_toNNReal _ p.atom]

private theorem reflect {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map Neg.neg = volume.withDensity (fun x ↦ f (-x)) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hn : Measurable (fun x ↦ g (-x)) := hg.comp measurable_neg
  have he : Measurable (fun x ↦ f (-x)) := hf.comp measurable_neg
  rw [lintegral_map hg measurable_neg,
    lintegral_withDensity_eq_lintegral_mul _ hf hn,
    lintegral_withDensity_eq_lintegral_mul _ he hg]
  rw [← lintegral_neg_eq_self ((fun x ↦ f (-x)) * g)]
  simp

/-- The absolutely continuous autocorrelation, including the orientation of subtraction. -/
theorem convolution_density (p : Trial a h) (t : ℝ) :
    lconvolution (density h) (fun x ↦ density h (-x)) volume t =
      ENNReal.ofReal (phi h t) := by
  have hi : Integrable (fun x ↦ h x * h (x + -t)) := by
    exact p.piece.product p.piece.integrable (-t)
  rw [← phi_even t, phi, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (p.nonneg x) (p.nonneg _))]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (p.nonneg x)]
  simp [density, add_comm]

private theorem domination (p : Trial a h) (lb : ∀ t ∈ Icc (-1:ℝ) 1,
    1 ≤ a * h t + a * h (-t) + phi h t) :
    volume.restrict (Icc (-1:ℝ) 1) ≤
      ENNReal.ofReal a • volume.withDensity (density h) +
      ENNReal.ofReal a • volume.withDensity (fun x ↦ density h (-x)) +
      (volume.withDensity (density h)).conv (volume.withDensity (fun x ↦ density h (-x))) := by
  have hf := p.dens_meas
  have hg : Measurable (fun x ↦ density h (-x)) := hf.comp measurable_neg
  have hs : Measurable (ENNReal.ofReal a • density h) := measurable_const.smul hf
  have ht : Measurable (ENNReal.ofReal a • (fun x ↦ density h (-x))) := measurable_const.smul hg
  rw [← withDensity_indicator_one measurableSet_Icc,
    conv_withDensity_eq_lconvolution hf hg, ← withDensity_smul _ hf, ← withDensity_smul _ hg,
    ← withDensity_add_left hs, ← withDensity_add_left (hs.add ht)]
  refine withDensity_mono (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc (-1:ℝ) 1
  · have key := ENNReal.ofReal_le_ofReal (lb _ ht)
    have hphi : 0 ≤ phi h t := integral_nonneg fun x ↦ mul_nonneg (p.nonneg _) (p.nonneg _)
    rw [ENNReal.ofReal_one, ENNReal.ofReal_add
        (add_nonneg (mul_nonneg p.atom (p.nonneg _)) (mul_nonneg p.atom (p.nonneg _))) hphi,
      ENNReal.ofReal_add (mul_nonneg p.atom (p.nonneg _)) (mul_nonneg p.atom (p.nonneg _)),
      ENNReal.ofReal_mul p.atom, ENNReal.ofReal_mul p.atom] at key
    simp only [indicator_of_mem ht, Pi.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      p.convolution_density]
    exact key
  · rw [indicator_of_notMem ht]
    exact bot_le

/-- Domination of Lebesgue measure, including the positive atom at lag zero. -/
theorem feasible (p : Trial a h) (lb : ∀ t ∈ Icc (-1:ℝ) 1,
    1 ≤ a * h t + a * h (-t) + phi h t) :
    SparseRulers.Feasible (measure a h) := by
  refine ⟨p.support, ?_⟩
  have : IsFiniteMeasure (volume.withDensity (density h)) := p.finite_dens
  have : IsFiniteMeasure (volume.withDensity (fun x ↦ density h (-x))) := by
    rw [← reflect p.dens_meas]
    infer_instance
  unfold measure
  rw [Measure.map_add _ _ measurable_neg, Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_dirac' measurable_neg, neg_zero, reflect p.dens_meas,
      Measure.add_conv, Measure.conv_add, Measure.conv_add]
  refine (p.domination lb).trans ?_
  let ν := volume.withDensity (density h)
  let ξ := volume.withDensity (fun x ↦ density h (-x))
  let D : Measure ℝ := a.toNNReal • Measure.dirac 0
  have he (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      D.conv ρ = ENNReal.ofReal a • ρ := by
    change (ENNReal.ofReal a • Measure.dirac 0).conv ρ = _
    rw [Measure.conv_smul_left, Measure.dirac_zero_conv]
  have hv : ν.conv D = ENNReal.ofReal a • ν := by rw [Measure.conv_comm, he]
  change ENNReal.ofReal a • ν + ENNReal.ofReal a • ξ + ν.conv ξ ≤
    D.conv D + D.conv ξ + (ν.conv D + ν.conv ξ)
  rw [he ξ, hv, add_comm (ENNReal.ofReal a • ν), add_assoc, add_assoc]
  simpa only [zero_add] using add_le_add_left (show (0 : Measure ℝ) ≤ D.conv D from bot_le)
    (ENNReal.ofReal a • ξ + (ENNReal.ofReal a • ν + ν.conv ξ))

end Trial

theorem trial (p : Profile a b h) : Trial a h := by
  refine ⟨p.atom.le,⟨p.measurable,⟨1/a,fun x ↦ ?_⟩,fun x hx ↦ ?_⟩,p.nonneg⟩
  · rw [abs_of_nonneg (p.nonneg _)]
    exact p.bound x
  exact p.off x (fun H ↦ hx ⟨p.start.le.trans H.1,H.2⟩)

theorem finite (p : Profile a b h) : IsFiniteMeasure (measure a h) := p.trial.finite

theorem support (p : Profile a b h) : measure a h (Icc (0:ℝ) 1)ᶜ = 0 := p.trial.support

theorem mass (p : Profile a b h) :
    (measure a h).real (Icc 0 1) = a + ∫ x, h x := p.trial.mass

theorem convolution_density (p : Profile a b h) (t : ℝ) :
    lconvolution (density h) (fun x ↦ density h (-x)) volume t =
      ENNReal.ofReal (phi h t) := p.trial.convolution_density t

theorem feasible (p : Profile a b h) (width : 1-2*b < 2*a^2) :
    SparseRulers.Feasible (measure a h) :=
  p.trial.feasible (fun _ ht ↦ p.density_lower width ht)

end Ruler170.Profile
end
