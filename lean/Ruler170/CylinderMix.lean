module

public import Ruler170.CylinderRise

/-! El mismo histograma paga los dos extremos. La longitud del conjunto
de integración para t positivo es 1-t, también para t = 1. -/

@[expose] public section
open Real MeasureTheory Measure Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder.Tip
open Bands Ruler170.Dual SparseRulers

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ≥0}

theorem right (h : 1 ≤ (u:ℝ)) :
    volume.withDensity (Profile.density (shape u)) ≤
      u • endStrip (cut u) + volume.withDensity (Profile.density (bump u)) := by
  let d : ℝ → ℝ≥0∞ := (Icc (cut u) 1).indicator 1
  have md : Measurable d := measurable_const.indicator measurableSet_Icc
  have eq : u • endStrip (cut u) = volume.withDensity ((u:ℝ≥0∞) • d) := by
    rw [withDensity_smul _ md]
    unfold d
    rw [withDensity_indicator_one measurableSet_Icc]
    rfl
  rw [eq,← withDensity_add_left (md.const_smul (u:ℝ≥0∞))]
  apply withDensity_mono
  apply Eventually.of_forall
  intro x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,d,Profile.density]
  by_cases k : x ∈ Icc (cut u) 1
  · rw [shape,indicator_of_mem k,indicator_of_mem k,Pi.one_apply,mul_one,
      ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_add u.coe_nonneg
        (nonneg (by linarith : 0 < (u:ℝ)) x)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (kink u) x with K|K
    · rw [bump,indicator_of_mem (show x ∈ Icc (kink u) 1 from ⟨K,k.2⟩)]
      linarith only
    rcases lt_or_eq_of_le K with k'|k'
    · exact (lt_of_not_ge (mt (above (by linarith : 0 < (u:ℝ)) x).mp k'.not_ge)).le.trans
        (le_add_of_nonneg_right (nonneg (by linarith) _))
    rw [bump,indicator_of_mem (show x ∈ Icc (kink u) 1 from ⟨k'.ge,k.2⟩)]
    linarith only
  rw [shape,indicator_of_notMem k,ENNReal.ofReal_zero]
  exact bot_le

theorem computed (h : 1 ≤ (u:ℝ)) {t : ℝ} (ht : t ∈ Icc (cut u) 1) :
    1 ≤ ∫⁻ x, Profile.density (shape u) (x+t)
      ∂((price u).toNNReal • dirac 0 + u • volume.restrict (Icc (0:ℝ) (1/(u:ℝ)^2))) := by
  have p : 0 < (u:ℝ) := by linarith
  have Q : 0 ≤ price u := by unfold price; positivity
  have S : Icc (0:ℝ) (1-t) ⊆ Icc (0:ℝ) (1/(u:ℝ)^2) :=
    Icc_subset_Icc le_rfl (by unfold cut at ht; linarith only [ht.1])
  have K : IntegrableOn (fun x ↦ rise u (x+t)) (Icc 0 (1-t)) :=
    (by unfold rise wave; fun_prop : Continuous (fun x ↦ rise u (x+t))).integrableOn_Icc
  have P (x : ℝ) : 0 ≤ rise u x := by unfold rise wave; positivity
  have D : ∫⁻ x in Icc (0:ℝ) (1-t), Profile.density (shape u) (x+t) =
      ENNReal.ofReal (∫ x in Icc (0:ℝ) (1-t), rise u (x+t)) := by
    rw [ofReal_integral_eq_lintegral_ofReal K (Eventually.of_forall fun x ↦ P (x+t))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Profile.density,shape,indicator_of_mem (show x+t ∈ Icc (cut u) 1 by
      exact ⟨by linarith only [ht.1,hx.1],by linarith only [hx.2]⟩)]
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac,zero_add]
  simp only [ENNReal.smul_def,smul_eq_mul]
  have F : (∫⁻ x in Icc (0:ℝ) (1-t), Profile.density (shape u) (x+t)) ≤
      ∫⁻ x in Icc (0:ℝ) (1/(u:ℝ)^2), Profile.density (shape u) (x+t) :=
    lintegral_mono' (restrict_mono_set _ S) le_rfl
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right F (u:ℝ≥0∞)))
  rw [D,Profile.density,shape,indicator_of_mem ht,
    ← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ Q,
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul Q,← ENNReal.ofReal_mul u.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg Q (P t))
      (mul_nonneg u.coe_nonneg (integral_nonneg fun x ↦ P (x+t))),
    balance p ht.2,ENNReal.ofReal_one]

theorem repair (h : 1 ≤ (u:ℝ)) (H : Guard μ (cut u))
    (l : u • volume.restrict (Icc (0:ℝ) (1/(u:ℝ)^2)) ≤ μ)
    (r : u • endStrip (cut u) ≤ μ) :
    Feasible (μ + Profile.measure (price u) (bump u)) := by
  have hf := (cap h).finite
  refine ⟨by rw [add_apply,H.support,(cap h).support,add_zero],?_⟩
  rw [← correlation_eq]
  apply band_cover (H.covers.trans (corr_mono (Measure.le_add_right le_rfl)))
  apply at_end (d:=Profile.density (shape u))
    ((by unfold rise wave; fun_prop : Measurable (rise u)).indicator
      measurableSet_Icc).ennreal_ofReal
  · exact (right h).trans (add_le_add r (Measure.le_add_left le_rfl))
  intro t ht
  apply (computed h ht).trans (lintegral_mono' ?_ le_rfl)
  rw [add_comm]
  exact add_le_add l (Measure.le_add_right le_rfl)

end Ruler170.Cylinder.Tip
#print axioms Ruler170.Cylinder.Tip.repair
