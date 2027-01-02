module

public import Ruler170.DriftIntegrated

/-! Una tarifa común para los dos rectángulos que llegan al hueco. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

namespace Ten

theorem step_cost {p x y δ : ℝ} (hp : p ≤ y) (hy : 0.0017 ≤ y) (hx : y ≤ x)
    (hd : 0 ≤ δ) (s : δ ≤ (y-0.0017)^2)
    (a : 0.0000163*y^2 ≤ (0.86*0.0000163+0.14*δ)*(y^2-δ)) :
    p ≤ x ∧ δ * (0.0000163 - reserve p) ≤ 0.0000163*((x-p)^2-reserve p) := by
  refine ⟨hp.trans hx,?_⟩
  have b := pow_le_pow_left₀ (sub_nonneg.mpr hp) (sub_le_sub_right hx p) 2
  unfold reserve
  split
  next h =>
    have l := pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left h.le y) 2
    linarith only [s,l,b]
  exact (price hd a).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right b _) (by norm_num))

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem two_steps (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (h : 0 < initial μ) (v : variance μ ≤ 0.00001622) :
    (probability μ (0.18-edge) - probability μ (0.20-edge)) / 3750 +
      probability μ (0.20-edge) / 690 ≤ variance μ := by
  let y := 0.18-edge
  let z := 0.20-edge
  let g := mark (Ici y) (1/3750)
  let f := mark (Ici z) (1/690-1/3750)
  have i : Integrable g (front μ) := (integrable_const _).indicator measurableSet_Ici
  have j : Integrable f (front μ) := (integrable_const _).indicator measurableSet_Ici
  have l := mean_limit hf hc h v
  have e : centre μ ≤ y := l.le.trans (by norm_num [y,edge])
  have yz : y ≤ z := by norm_num [y,z,edge]
  have r : (∫ x, g x + f x ∂front μ) ≤ variance μ * initial μ := by
    apply integrated hf hc h v (i.add j)
    intro x _ ne
    change g x + f x ≠ 0 at ne
    change centre μ ≤ x ∧ (g x + f x) * _ ≤ _
    unfold g f mark at ne ⊢
    by_cases t : x ∈ Ici z
    · have a : x ∈ Ici y := yz.trans t
      rw [indicator_of_mem a,indicator_of_mem t,add_sub_cancel]
      exact step_cost (e.trans yz) (by norm_num [z,edge]) t
        (by norm_num) (by norm_num [z,edge]) (by norm_num [z,edge])
    rw [indicator_of_notMem t,add_zero] at ne ⊢
    by_cases a : x ∈ Ici y
    · rw [indicator_of_mem a]
      exact step_cost e (by norm_num [y,edge]) a
        (by norm_num) (by norm_num [y,edge]) (by norm_num [y,edge])
    exact (ne (indicator_of_notMem a _)).elim
  have u : (∫ x, g x ∂front μ) = Windows.count μ y * (1/3750) :=
    integral_indicator_const _ measurableSet_Ici
  have w : (∫ x, f x ∂front μ) = Windows.count μ z * (1/690-1/3750) :=
    integral_indicator_const _ measurableSet_Ici
  rw [integral_add i j, u, w] at r
  change (Windows.count μ y / initial μ - Windows.count μ z / initial μ) / 3750 +
    Windows.count μ z / initial μ / 690 ≤ variance μ
  rw [← sub_div,div_right_comm,div_right_comm (Windows.count μ z),← add_div,div_le_iff₀ h]
  linarith only [r]

end Ten

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @Ten.step_cost
#check @Ten.two_steps
#print axioms Ten.two_steps
