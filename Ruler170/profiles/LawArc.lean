module

public import Profiles.Arc

/-! # The pushed probability profile before normalization -/
@[expose] public section
open MeasureTheory SparseRulers SparseRulers.Profiles SparseRulers.Histogram
open scoped ENNReal NNReal
namespace Ruler170.Example
open Ruler170.Pairs
noncomputable def carrier : Set ℝ := Set.Icc (35/256) 1

theorem starts_high (i : Fin 256) (hi : 0 < weights i) : (35:ℝ)/256 ≤ i.val*width := by
  have hh : 35 ≤ i.val := le_of_not_gt (fun hl ↦ hi.ne' (vacant i hl))
  have hi' : (35:ℝ) ≤ i.val := by exact_mod_cast hh
  unfold width
  linarith

private theorem body_zero {m : ℕ} (a : Fin m → ℕ) {h : ℝ} (hh : (m:ℝ)*h=1)
    (hpos : 0 ≤ h) (low : ∀ i : Fin m, 0 < a i → (35:ℝ)/256 ≤ i.val*h)
    {E : Set ℝ} (he : (E ∩ carrier).Subsingleton) : base (siteOf a) h E = 0 := by
  let body := base (siteOf a) h
  have body_support : body carrierᶜ = 0 := support_base a hh hpos low
  change body E = 0
  have hz : body (E ∩ carrier) = 0 := by
    unfold body
    rw [base,sum_apply]
    apply Finset.sum_eq_zero
    intro p _
    apply le_antisymm _ bot_le
    exact ((Measure.restrict_le_self (μ:=volume) (s:=_)) (E ∩ carrier)).trans (he.measure_zero volume).le
  have hd : body (E \ carrier) = 0 := measure_mono_null (fun _ h ↦ h.2) body_support
  rw [←measure_inter_add_sdiff E (show MeasurableSet carrier from measurableSet_Icc),hz,hd,add_zero]

noncomputable abbrev pushed (p : ℝ) := (law : Measure ℝ).map (wind p)
noncomputable abbrev reference (p : ℝ) := (seg (-1) 1).map (wind p)

variable {p : ℝ}
private theorem atomic_aux {m : ℕ} (a : Fin m → ℕ) {h : ℝ} (hh : (m:ℝ)*h=1)
    (hpos : 0 ≤ h) (low : ∀ i : Fin m, 0 < a i → (35:ℝ)/256 ≤ i.val*h)
    {E : Set (AddCircle p)} (hE : MeasurableSet E)
    (hc : (wind p ⁻¹' E ∩ carrier).Subsingleton) :
    (withAtom a h fixed scaleV).map (wind p) E = (fixed:ℝ≥0∞) * E.indicator (fun _ ↦ (1:ℝ≥0∞)) 0 := by
  rw [Measure.map_apply wind_meas hE,withAtom]
  rw [add_apply,smul_apply,smul_apply,body_zero a hh hpos low hc,
    smul_zero,add_zero,Measure.dirac_apply' _ (wind_meas hE)]
  by_cases hz : 0 ∈ E
  · simp [Set.indicator,hz]
  · simp [Set.indicator,hz]

theorem atomic_only {E : Set (AddCircle p)} (hE : MeasurableSet E)
    (hh : (wind p ⁻¹' E ∩ carrier).Subsingleton) :
    pushed p E = (fixed:ℝ≥0∞) * E.indicator (fun _ ↦ (1:ℝ≥0∞)) 0 :=
  atomic_aux weights (show (256:ℝ)*width=1 by norm_num [width]) width_pos.le starts_high hE hh

theorem pushed_point (hp : 1+width < p) (x : AddCircle p) :
    pushed p {x} = if x = 0 then (fixed:ℝ≥0∞) else 0 := by
  classical
  have hi : Set.InjOn (wind p) carrier := by
    apply (AddCircle.injOn_coe_Ico p 0).mono
    exact fun y hy ↦ ⟨le_trans (by norm_num) hy.1,by linarith [hy.2,width_pos]⟩
  rw [atomic_only (measurableSet_singleton _) (fun y hy z hz ↦
    hi hy.2 hz.2 ((show wind p y = x from hy.1).trans (show wind p z = x from hz.1).symm))]
  by_cases hx : x = 0
  · simp [hx]
  · simp [Set.indicator,hx,Ne.symm hx]

theorem pushed_gap (hp : 1+width < p) : pushed p (arc p) = 0 := by
  have empty (x : ℝ) (hx : x ∈ wind p ⁻¹' arc p ∩ carrier) : False := by
    have hg := ((near_arc hp (show x ∈ Set.Icc (-1:ℝ) 1 from
      ⟨le_trans (by norm_num) hx.2.1,hx.2.2⟩)).mp hx.1).1.2
    unfold width at hg
    linarith [hx.2.1]
  rw [atomic_only arc_meas (fun x hx ↦ (empty x hx).elim)]
  simp [Set.indicator,arc]

theorem pushed_total : (pushed p Set.univ).toReal = 10001341/6400000 := by
  rw [pushed,Measure.map_apply wind_meas MeasurableSet.univ,Set.preimage_univ]
  exact law_mass

theorem reference_total : (reference p Set.univ).toReal = 2 := by
  rw [reference,Measure.map_apply wind_meas MeasurableSet.univ,Set.preimage_univ,
    seg,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

theorem huge (hp : 1+width < p) :
    ENNReal.ofReal (5/4) * ENNReal.ofReal (2*width) ≤ diff (pushed p) (arc p) := by
  have h := Measure.map_mono excess (wind_meas (p:=p))
  rw [push_diff,Measure.map_smul _ wind_meas.aemeasurable] at h
  have h' := h (arc p)
  rwa [smul_apply,smul_eq_mul,arc_eval hp le_rfl width_le] at h'
end Ruler170.Example
