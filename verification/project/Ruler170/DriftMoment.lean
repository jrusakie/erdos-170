module

public import Ruler170.DriftCones

/-! Separación del coste del centro y del excedente de segundo momento en la cola. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {p y : ℝ}

theorem centre_cap (h : 0 < initial μ) : centre μ ≤ 0.05 := by
  have i : Integrable (fun x ↦ x) (front μ) :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have e : ∀ᵐ x ∂front μ, x ≤ 0.05 :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ x ↦ by linarith only [x.2]
  have z := integral_mono_ae i (integrable_const 0.05) e
  rw [integral_const,smul_eq_mul,front_mass,mul_comm] at z
  exact (div_le_iff₀ h).mpr z

theorem pointwise (hp : 0 < p) (e : p ≤ y) {x : ℝ} (hx : 0 ≤ x) :
    0.14*p^2 + mark (Ici y) ((y-p)^2-0.14*p^2) x + bill p x * p^2 ≤ (x-p)^2 := by
  unfold mark
  by_cases a : x ∈ Ici y
  · rw [indicator_of_mem a]
    have b := pow_le_pow_left₀ (sub_nonneg.mpr e) (show y-p ≤ x-p by linarith only [show y ≤ x from a]) 2
    linarith only [b,mul_nonpos_of_nonpos_of_nonneg (far_cost hp.le (e.trans a)) (sq_nonneg p)]
  rw [indicator_of_notMem a]
  linarith only [near_cost hp hx]

theorem moment (hf : Feasible μ) (fl : Late μ) (h : 0 < initial μ)
    (hp : 0.0017 ≤ p) (hu : p ≤ 0.05) (e : p ≤ y) :
    0.14*p^2 + probability μ y * ((y-p)^2-0.14*p^2) ≤ second μ p / initial μ := by
  let c := (y-p)^2-0.14*p^2
  have m : Integrable (mark (Ici y) c) (front μ) :=
    (integrable_const _).indicator measurableSet_Ici
  have k : Integrable (fun x ↦ 0.14*p^2 + mark (Ici y) c x) (front μ) :=
    (integrable_const _).add m
  have b := (bill_int μ p).mul_const (p^2)
  have f : ∀ᵐ x ∂front μ, x ∈ Ico (0:ℝ) (1/20) := ae_restrict_mem measurableSet_Ico
  have z : (∫ x, 0.14*p^2 + mark (Ici y) c x + bill p x * p^2 ∂front μ) ≤ second μ p :=
    integral_mono_ae (k.add b) (second_int μ p) <|
      f.mono fun _ hx ↦ pointwise (by linarith only [hp]) e hx.1
  rw [integral_add k b,integral_add (integrable_const _) m,integral_const,smul_eq_mul,
    front_mass,integral_mul_const] at z
  have mk : (∫ x, mark (Ici y) c x ∂front μ) = Windows.count μ y * c :=
    integral_indicator_const _ measurableSet_Ici
  rw [mk] at z
  have t := mul_nonneg (paid hf fl hp hu) (sq_nonneg p)
  rw [probability,div_mul_eq_mul_div,le_div_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
  dsimp [c] at z
  linarith only [z,t]

theorem mean_cost (hf : Feasible μ) (fl : Late μ) (h : 0 < initial μ)
    (hp : 0.0017 ≤ centre μ) : 0.14*(centre μ)^2 ≤ variance μ := by
  have i := centre_cap h
  have z := moment hf fl h hp i (y := 1) (by linarith)
  have a : 0 ≤ probability μ 1 := div_nonneg measureReal_nonneg h.le
  have b : 0 ≤ (1-centre μ)^2-0.14*(centre μ)^2 := by
    linarith only [sq_nonneg (centre μ),i]
  exact (le_add_of_nonneg_right (mul_nonneg a b)).trans z

theorem mean_limit (hf : Feasible μ) (fl : Late μ) (h : 0 < initial μ)
    (v : variance μ ≤ 0.00001622) : centre μ < 0.01077 := by
  by_contra! p
  have c := mean_cost hf fl h (by linarith only [p])
  linarith only [v,c,pow_le_pow_left₀ (by norm_num) p 2]

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @moment
#check @mean_limit
#print axioms moment
#print axioms mean_limit
