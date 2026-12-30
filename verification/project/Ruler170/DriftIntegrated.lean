module

public import Ruler170.DriftFive

/-! Un solo precio integrado para todas las colas de la ley del frente. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

namespace Ten

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def reserve (p : ℝ) : ℝ := if p < 0.0017 then 0 else 0.14*p^2

theorem floor_cost (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (h : 0 < initial μ) :
    reserve (centre μ) ∈ Icc (0:ℝ) (variance μ) ∧
    ∃ f : ℝ → ℝ, Integrable f (front μ) ∧ 0 ≤ ∫ x, f x ∂front μ ∧
      (∀ x, centre μ ≤ x → f x ≤ 0) ∧
      ∀ x, 0 ≤ x → reserve (centre μ) + f x ≤ (x-centre μ)^2 := by
  unfold reserve
  split
  · exact ⟨⟨le_rfl,variance_nonneg μ⟩,fun _ ↦ 0,integrable_zero _ ℝ (front μ),
      by simp,fun _ _ ↦ le_rfl,fun x _ ↦ by rw [add_zero]; exact sq_nonneg _⟩
  next hp =>
    obtain ⟨f,i,j,m,n⟩ := certificate hf hc (le_of_not_gt hp) (centre_cap h)
    refine ⟨⟨by positivity,mean_cost hf hc h (le_of_not_gt hp)⟩,f,i,j,m,fun x hx ↦ ?_⟩
    have z := n x hx
    rcases le_total ((x-centre μ)^2) (0.14*(centre μ)^2) with l|l
    · rw [min_eq_left l,max_eq_left (sub_nonneg.mpr l)] at z
      linarith only [z]
    rw [min_eq_right l,max_eq_right (sub_nonpos.mpr l),add_zero] at z
    exact z

/-- El suelo sólo se descuenta una vez, incluso si hay varios cortes. -/
theorem integrated (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (h : 0 < initial μ) (v : variance μ ≤ 0.00001622)
    {g : ℝ → ℝ} (i : Integrable g (front μ))
    (ok : ∀ x, 0 ≤ x → g x ≠ 0 → centre μ ≤ x ∧
      g x * (0.0000163 - reserve (centre μ)) ≤ 0.0000163*((x-centre μ)^2-reserve (centre μ))) :
    (∫ x, g x ∂front μ) ≤ variance μ * initial μ := by
  obtain ⟨hs,f,j,b,m,c⟩ := floor_cost hf hc h
  let s := reserve (centre μ)
  let d : ℝ := 0.0000163
  have a : Integrable (fun x ↦ s + f x) (front μ) := (integrable_const _).add j
  have fs : ∀ᵐ x ∂front μ, x ∈ Ico (0:ℝ) (1/20) := ae_restrict_mem measurableSet_Ico
  have z : (∫ x, (d-s)*g x + d*(s+f x) ∂front μ) ≤ d * second μ (centre μ) := by
    rw [second,← integral_const_mul]
    apply integral_mono_ae ((i.const_mul _).add (a.const_mul _)) ((second_int μ _).const_mul _)
    filter_upwards [fs] with x hx
    change (d-s)*g x + d*(s+f x) ≤ d*(x-centre μ)^2
    by_cases q : g x = 0
    · rw [q,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_left (c x hx.1) (by unfold d; norm_num)
    obtain ⟨e,l⟩ := ok x hx.1 q
    unfold s d
    linarith only [l,m x e]
  rw [integral_add (i.const_mul _) (a.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) j,integral_const,smul_eq_mul,front_mass] at z
  have e : second μ (centre μ) = variance μ * initial μ := (div_mul_cancel₀ _ h.ne').symm
  rw [e] at z
  have t : 0 < d - s := by unfold d s; linarith only [hs.2,v]
  apply le_of_mul_le_mul_left _ t
  have k := mul_le_mul_of_nonneg_right
    (show variance μ ≤ d by unfold d; linarith only [v]) (mul_nonneg hs.1 h.le)
  unfold d s at *
  linarith only [z,b,k]

end Ten

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @Ten.floor_cost
#check @Ten.integrated
#print axioms Ten.integrated
