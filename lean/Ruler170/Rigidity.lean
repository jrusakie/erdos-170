module

public import Ruler170.ReferenceMeasure
public import Ruler170.Endpoint

/-!
# Rigidity from the terminal interval

A bound on the mass of short right intervals forces a left atom for
any feasible measure. In particular, agreement with a profile on its
density interval implies domination on the entire line. Equality of
mass then determines the remaining part, including all endpoint atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory Measure Filter Set
open scoped ENNReal

namespace Ruler170

theorem Endpoint.atom_lower_of_tail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : SparseRulers.Feasible μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (tail : ∀ r : ℝ, 0 < r → r ≤ b → μ.real (Ioc (1-r) 1) ≤ r/a) :
    ENNReal.ofReal a ≤ μ {0} := by
  let r (n : ℕ) := min b (1 / (n+1 : ℝ))
  have pos (n : ℕ) : 0 < r n := lt_min hb (by positivity)
  have bd (n : ℕ) : r n ≤ b := min_le_left _ _
  have sub : (⋂ n : ℕ, Ico (0 : ℝ) (r n)) ⊆ {0} := by
    intro x hx
    have H := mem_iInter.mp hx
    have h₀ : 0 ≤ x := (H 0).1
    change x = 0
    by_contra he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne h₀ (Ne.symm he))
    exact (H n).2.not_ge ((min_le_right _ _).trans hn.le)
  have dec : Antitone (fun n : ℕ => Ico (0 : ℝ) (r n)) := by
    intro n m h
    apply Ico_subset_Ico_right
    exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))
  refine le_trans ?_ (measure_mono sub)
  rw [dec.measure_iInter (μ := μ) (fun _ => measurableSet_Ico.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n => ?_
  have h := Endpoint.masses hμ (pos n) ((bd n).trans hb')
  have e := h.trans (mul_le_mul_of_nonneg_left (tail _ (pos n) (bd n)) measureReal_nonneg)
  rw [← mul_div_assoc, le_div_iff₀ ha, mul_comm (r n)] at e
  have H := le_of_mul_le_mul_right e (pos n)
  simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using ENNReal.ofReal_le_ofReal H

namespace Profile
variable {a b : ℝ} {h : ℝ → ℝ}

/-- The flat end is a consequence of the first equation alone. -/
theorem flat (p : Profile a b h) {t : ℝ} (ht : 1-b ≤ t) (ht' : t ≤ 1) :
    h t = 1/a := by
  have z : phi h t = 0 := by
    have eq : (fun x : ℝ => h x * h (x+t)) = fun _ => 0 := by
      funext x
      rcases lt_trichotomy x b with lt|eq|gt
      · rw [p.off x (fun H => lt.not_ge H.1), zero_mul]
      · rw [eq, p.boundary, zero_mul]
      · rw [p.off (x+t) (fun H => (show 1 < x+t by linarith).not_ge H.2), mul_zero]
    rw [phi,eq,integral_zero]
  have e := p.eqn t ⟨by linarith [p.half],ht'⟩
  rw [z,add_zero] at e
  rw [eq_div_iff p.atom.ne', mul_comm, e]

theorem tail (p : Profile a b h) {r : ℝ} (hr : 0 < r) (hr' : r ≤ b) :
    (measure a h).real (Ioc (1-r) 1) = r/a := by
  have hnot : (0:ℝ) ∉ Ioc (1-r) 1 := fun H => (show 0 ≤ 1-r by linarith [p.half]).not_gt H.1
  have he : (∫⁻ x in Ioc (1-r) 1, density h x) =
      ∫⁻ _ in Ioc (1-r) 1, ENNReal.ofReal (1/a) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact congrArg ENNReal.ofReal (p.flat (by linarith [hx.1]) hx.2)
  rw [measureReal_def, measure, add_apply, withDensity_apply _ measurableSet_Ioc, he,
    setLIntegral_const, smul_apply, dirac_apply, indicator_of_notMem hnot, smul_zero, zero_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by exact one_div_nonneg.mpr p.atom.le)]
  change 1/a * volume.real (Ioc (1-r) 1) = _
  rw [Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel]
  ring

theorem dominates_of_tail (p : Profile a b h) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : SparseRulers.Feasible μ)
    (same : μ.restrict (Icc b 1) = (measure a h).restrict (Icc b 1)) :
    measure a h ≤ μ := by
  have hs : ∀ r : ℝ, 0 < r → r ≤ b → μ.real (Ioc (1-r) 1) ≤ r/a := by
    intro r hr hr'
    have sub : Ioc (1-r) 1 ⊆ Icc b 1 := fun _ hx => ⟨by linarith [p.half,hx.1], hx.2⟩
    have e := congrArg (fun ν : Measure ℝ => ν (Ioc (1-r) 1)) same
    simp only [restrict_apply' measurableSet_Icc,inter_eq_left.mpr sub] at e
    rw [← p.tail hr hr',measureReal_def,measureReal_def,e]
  have atom := Endpoint.atom_lower_of_tail hμ p.atom p.start (by linarith [p.half]) hs
  have hd : (volume.withDensity (density h)) (Icc b 1)ᶜ = 0 := by
    have meas : Measurable (density h) := p.measurable.ennreal_ofReal
    rw [withDensity_apply_eq_zero meas]
    have he : {x | density h x ≠ 0} ∩ (Icc b 1)ᶜ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.1 ?_
      simp [density, p.off x hx.2]
    rw [he,measure_empty]
  have rest : (measure a h).restrict (Icc b 1)ᶜ ≤ μ.restrict (Icc b 1)ᶜ := by
    apply Measure.le_iff.mpr
    intro s hS
    rw [restrict_apply hS, restrict_apply hS, measure, add_apply,
      measure_mono_null inter_subset_right hd, add_zero, smul_apply]
    by_cases hz : (0:ℝ) ∈ s ∩ (Icc b 1)ᶜ
    · rw [dirac_apply_of_mem hz, ENNReal.smul_def, smul_eq_mul, mul_one]
      exact atom.trans (measure_mono (singleton_subset_iff.mpr hz))
    rw [dirac_apply, indicator_of_notMem hz, smul_zero]
    exact bot_le
  have res := add_le_add (le_of_eq same.symm) rest
  simpa only [restrict_add_restrict_compl measurableSet_Icc] using res

theorem tail_rigidity (p : Profile a b h) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : SparseRulers.Feasible μ)
    (same : μ.restrict (Icc b 1) = (measure a h).restrict (Icc b 1))
    (small : μ.real (Icc 0 1) ≤ a + ∫ x, h x) :
    μ = measure a h := by
  have := p.finite
  have hle := p.dominates_of_tail hμ same
  refine (Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle univ) ?_)).symm
  have full (ν : Measure ℝ) (hu : ν (Icc (0:ℝ) 1)ᶜ = 0) : ν (Icc 0 1) = ν univ := by
    simpa only [hu,add_zero] using measure_add_measure_compl (μ := ν) (s := Icc (0:ℝ) 1) measurableSet_Icc
  rw [← p.mass,measureReal_def,measureReal_def,full μ hμ.1,full _ p.support] at small
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp small

end Profile
end Ruler170
end
