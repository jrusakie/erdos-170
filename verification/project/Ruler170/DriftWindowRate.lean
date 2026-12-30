module

public import Ruler170.DriftTwoSteps

/-! El precio de dos ventanas anidadas es el máximo de los cargos. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def windowRate (μ : Measure ℝ) :=
  max (3750*μ.real (Ioc 0.18 0.20)) (690*μ.real (Ioc 0.18 0.22))

theorem window_sum (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.real (Ioc 0.18 0.20) + μ.real (Ioc 0.20 0.22) = μ.real (Ioc 0.18 0.22) := by
  have dj : Disjoint (Ioc (0.18:ℝ) 0.20) (Ioc 0.20 0.22) :=
    disjoint_left.mpr fun _ l r ↦ r.1.not_ge l.2
  rw [← measureReal_union dj measurableSet_Ioc,Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]

theorem extra_le_rate (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (h : 0 < initial μ) (v : variance μ ≤ 0.00001622) :
    extra μ ≤ variance μ * windowRate μ := by
  have p : 0 ≤ probability μ (0.20-edge) := div_nonneg measureReal_nonneg h.le
  have q : probability μ (0.20-edge) ≤ probability μ (0.18-edge) :=
    div_le_div_of_nonneg_right (measureReal_mono (Ici_subset_Ici.mpr (by norm_num [edge]))) h.le
  have a : 3750*μ.real (Ioc 0.18 0.20) ≤ windowRate μ := le_max_left _ _
  have b : 690*μ.real (Ioc 0.18 0.22) ≤ windowRate μ := le_max_right _ _
  have e : 0 ≤ windowRate μ := (mul_nonneg (by norm_num) measureReal_nonneg).trans a
  rw [← window_sum] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Ten.two_steps hf hc h v) e)
  unfold extra
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr q),mul_le_mul_of_nonneg_left b p]

theorem Five.of_windows (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {p v : ℝ} (b : v ≤ 0.00001622) (lo : 0.621922674 ≤ initial μ)
    (hi : initial μ ≤ 0.63028717) (s : second μ p ≤ v * initial μ)
    (g : μ.real (Icc 0.05 0.18) + v * windowRate μ ≤ 0.004416)
    (t : μ.real (Icc 0 0.18) + v * windowRate μ ≤ 0.63281246) : Five μ := by
  have h : 0 < initial μ := lt_of_lt_of_le (by norm_num) lo
  have m := (variance_le h p).trans ((div_le_iff₀ h).mpr s)
  have f := (extra_le_rate hf hc h (m.trans b)).trans (mul_le_mul_of_nonneg_right m
    (show 0 ≤ windowRate μ from (mul_nonneg (by norm_num) measureReal_nonneg).trans
      (le_max_left _ _)))
  exact ⟨lo,hi,m.trans b,(add_le_add le_rfl f).trans g,(add_le_add le_rfl f).trans t⟩

theorem window_improves {v : ℝ} (hv : 0 ≤ v) : v * windowRate μ ≤ levy μ v := by
  unfold windowRate levy
  rw [← window_sum, mul_max_of_nonneg _ _ hv]
  apply max_le
  · linarith only [mul_nonneg hv (show 0 ≤ μ.real (Ioc 0.20 0.22) from measureReal_nonneg)]
  linarith only [mul_nonneg hv (show 0 ≤ μ.real (Ioc 0.18 0.20) from measureReal_nonneg)]

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @extra_le_rate
#check @Five.of_windows
#check @window_improves
#print axioms extra_le_rate
#print axioms Five.of_windows
#print axioms window_improves
