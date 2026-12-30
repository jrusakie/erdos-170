module

public import Ruler170.DriftRates

/-! Siete desigualdades para la medida orientada, sin la ventana corta. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

open Ruler170.Dual

/-- El cargo por los dos tramos de la derecha usa la varianza real. -/
def levy (μ : Measure ℝ) (v : ℝ) :=
  3750*v * μ.real (Ioc 0.18 0.20) + 690*v * μ.real (Ioc 0.20 0.22)

structure Seven (μ : Measure ℝ) : Prop where
  low : 0.621922674 ≤ initial μ
  high : initial μ ≤ 0.63028717
  var : variance μ ≤ 0.00001622
  gap : μ.real (Icc 0.05 0.18) + extra μ ≤ 0.004416
  total : μ.real (Icc 0 0.18) + extra μ ≤ 0.63281246
  early : (fold μ).real (Icc 0.16 1) ≤ 2*initial μ*0.00059053
  late : (fold μ).real (Icc 0.20 1) ≤ 2*initial μ*0.00024125

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem late_of_high (hi : initial μ ≤ 0.63028717)
    (lt : (fold μ).real (Icc 0.20 1) ≤ 2*initial μ*0.00024125) : Late μ := by
  unfold Late
  linarith only [hi,lt]

theorem cover_extra (hf : Feasible μ) (fl : Late μ) (h : 0 < initial μ)
    {v : ℝ} (m : variance μ ≤ v) (hv : v ≤ 0.00001622) : extra μ ≤ levy μ v := by
  have t := m.trans hv
  have a := (eighteen hf fl h t).trans (mul_le_mul_of_nonneg_left m (by norm_num))
  have b := (twenty hf fl h t).trans (mul_le_mul_of_nonneg_left m (by norm_num))
  exact add_le_add (mul_le_mul_of_nonneg_right a measureReal_nonneg)
    (mul_le_mul_of_nonneg_right b measureReal_nonneg)

/-- En una hoja se pueden certificar las siete filas lineales con p y v fijos. -/
theorem Seven.of_linear (hf : Feasible μ) {p v : ℝ} (b : v ≤ 0.00001622)
    (lo : 0.621922674 ≤ initial μ) (hi : initial μ ≤ 0.63028717)
    (s : second μ p ≤ v * initial μ)
    (g : μ.real (Icc 0.05 0.18) + levy μ v ≤ 0.004416)
    (t : μ.real (Icc 0 0.18) + levy μ v ≤ 0.63281246)
    (e : (fold μ).real (Icc 0.16 1) ≤ 2*initial μ*0.00059053)
    (l : (fold μ).real (Icc 0.20 1) ≤ 2*initial μ*0.00024125) : Seven μ := by
  have h : 0 < initial μ := lt_of_lt_of_le (by norm_num) lo
  have m := (variance_le h p).trans ((div_le_iff₀ h).mpr s)
  have f := cover_extra hf (late_of_high hi l) h m b
  exact ⟨lo,hi,m.trans b,(add_le_add le_rfl f).trans g,(add_le_add le_rfl f).trans t,e,l⟩

theorem Seven.core {a b : ℝ} (e : Seven μ) (hf : Feasible μ)
    (al : 0.62660077360 ≤ a) (au : a ≤ 0.62660077362) (bl : 0.16 ≤ b) (bu : b ≤ edge) :
    Core a b μ := by
  have i : 0 < initial μ := lt_of_lt_of_le (by norm_num) e.low
  obtain ⟨g,t⟩ := joint i bu
  obtain ⟨x,y⟩ := payment hf bl
  rw [← even hf (by norm_num : (0:ℝ) < 0.16)] at x
  rw [← even hf (by norm_num : (0:ℝ) < 0.2),show (0.2:ℝ) = 0.20 by norm_num] at y
  refine ⟨by linarith only [e.low],by linarith only [e.high],by linarith only [e.low,au],
    by linarith only [e.high,al],e.var,?_,g.trans e.gap,t.trans e.total,?_,?_,?_⟩
  · rw [gap_eq]
    exact div_nonneg measureReal_nonneg i.le
  · rw [excessMass,div_le_iff₀ i]
    linarith only [x,e.early]
  · rw [div_le_iff₀ i]
    linarith only [y,e.late]
  have z (y : ℝ) : 0 ≤ probability μ y := div_nonneg measureReal_nonneg i.le
  have b : 0 ≤ extra μ :=
    add_nonneg (mul_nonneg (z _) measureReal_nonneg) (mul_nonneg (z _) measureReal_nonneg)
  exact short hf (late_of_high e.high e.late) i e.var ((le_add_of_nonneg_right b).trans e.gap)

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @Seven.of_linear
#check @Seven.core
#print axioms Seven.of_linear
#print axioms Seven.core
