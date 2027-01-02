module

public import Ruler170.TreeCoreLine

/-!
# Eight scalar rows for the local comparison

The short crossing uses only the back window up to 0.07. Tangency
replaces two separate bounds for this window and the mean. The two
further rectangles are charged directly in both gap bounds.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Localization
open Windows SparseRulers Reduction Ruler170.Dual

structure Rates where
  u : ℝ
  p : ℝ
  v : ℝ
  z : ℝ

namespace Rates

def Valid (q : Rates) : Prop :=
  0.621922674 ≤ q.u ∧ q.p < 0.18-edge ∧ q.v ≤ 0.00001622 ∧ 0 < q.z

def rate (q : Rates) (x : ℝ) := q.v / (x-edge-q.p)^2

def charge (q : Rates) (μ : Measure ℝ) :=
  q.rate 0.18 * μ.real (Ioc 0.18 0.20) + q.rate 0.20 * μ.real (Ioc 0.20 0.22)

structure Eight (q : Rates) (μ : Measure ℝ) (s₁₆ s₂₀ : ℝ) : Prop where
  low : q.u ≤ initial μ
  high : initial μ ≤ 0.63028717
  sq : second μ q.p ≤ q.v * initial μ
  short : μ.real (Icc 0.05 0.07) + 11.4*q.z*((∫ x, x ∂front μ) / q.u) ≤
    5.70*q.z*(0.06-q.z)
  gap : μ.real (Icc 0.05 0.18) + q.charge μ ≤ 0.004416
  total : μ.real (Icc 0 0.18) + q.charge μ ≤ 0.63281246
  early : s₁₆ ≤ 2*initial μ*0.00059053
  late : s₂₀ ≤ 2*initial μ*0.00024125

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {q : Rates} {s₁₆ s₂₀ : ℝ}

theorem short_cross (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (cross μ).real (Ioo 0 0.02) ≤ Windows.count μ 0.03 * μ.real (Icc 0.05 0.07) := by
  refine le_trans (b := Windows.count μ 0.03 * (back μ).real (Icc 0.05 0.07)) ?_
    (mul_le_mul_of_nonneg_left (back_le _ _) measureReal_nonneg)
  rw [Windows.count,← measureReal_prod_prod]
  apply Windows.cover measurableSet_Ioo
  intro x hx y hy d
  exact ⟨show 0.03 ≤ x by linarith [d.2,hy.1],
    ⟨by linarith [hy.1],by linarith [d.2,hx.2]⟩⟩

theorem Eight.payment_short (e : q.Eight μ s₁₆ s₂₀) (h : q.Valid) :
    (cross μ).real (Ioo 0 0.02) / initial μ ≤ 5.70*variance μ := by
  have u : 0 < q.u := lt_of_lt_of_le (by norm_num) h.1
  have a := u.trans_le e.low
  have z := h.2.2.2
  have m : centre μ ≤ (∫ x, x ∂front μ)/q.u :=
    div_le_div_of_nonneg_left
      (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ico).mono fun _ k ↦ k.1)) u e.low
  have t := (add_le_add_right (mul_le_mul_of_nonneg_left m
    (by positivity : 0 ≤ 11.4*q.z)) (μ.real (Icc 0.05 0.07))).trans e.short
  have g : 0 ≤ μ.real (Icc 0.05 0.07) := measureReal_nonneg
  have b : centre μ < 0.03 := by
    apply lt_of_mul_lt_mul_left _ z.le
    linarith only [t,g,sq_pos_of_pos z]
  have s : μ.real (Icc 0.05 0.07) ≤ 5.70*(0.03-centre μ)^2 := by
    linarith only [t,sq_nonneg (0.03-centre μ-q.z)]
  have c := mul_le_mul_of_nonneg_right (Windows.tail a b) g
  unfold probability at c
  rw [div_mul_eq_mul_div] at c
  refine (div_le_div_of_nonneg_right (short_cross μ) a.le).trans (c.trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr b))]
  change variance μ * _ ≤ _
  calc
    _ ≤ variance μ * (5.70*(0.03-centre μ)^2) :=
      mul_le_mul_of_nonneg_left s (variance_nonneg μ)
    _ = _ := by ring

theorem Eight.extra_le (e : q.Eight μ s₁₆ s₂₀) (h : q.Valid) : extra μ ≤ q.charge μ := by
  have a : 0 < initial μ := (lt_of_lt_of_le (by norm_num) h.1).trans_le e.low
  have P {x : ℝ} (hx : 0.18 ≤ x) : probability μ (x-edge) ≤ q.rate x := by
    refine (Windows.tail a (h.2.1.trans_le (sub_le_sub_right hx edge))).trans ?_
    exact div_le_div_of_nonneg_right ((div_le_iff₀ a).mpr e.sq) (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (P le_rfl) measureReal_nonneg)
    (mul_le_mul_of_nonneg_right (P (by norm_num)) measureReal_nonneg)

theorem Eight.core {a b : ℝ} (e : q.Eight μ (waste μ 0.16) (waste μ 0.20))
    (h : q.Valid) (hf : Feasible μ) (al : 0.62660077360 ≤ a) (au : a ≤ 0.62660077362)
    (bl : 0.16 ≤ b) (bu : b ≤ edge) : Core a b μ := by
  have l := h.1.trans e.low
  have i : 0 < initial μ := lt_of_lt_of_le (by norm_num) l
  obtain ⟨g,t⟩ := joint i bu
  have E := e.extra_le h
  obtain ⟨x,y⟩ := payment hf bl
  refine ⟨by linarith only [l], by linarith only [e.high], by linarith only [l,au],
    by linarith only [e.high,al], (variance_le i q.p).trans
      (((div_le_iff₀ i).mpr e.sq).trans h.2.2.1), ?_,
    g.trans ((add_le_add le_rfl E).trans e.gap),
    t.trans ((add_le_add le_rfl E).trans e.total), ?_, ?_, e.payment_short h⟩
  · rw [gap_eq]
    exact div_nonneg measureReal_nonneg i.le
  · rw [excessMass,div_le_iff₀ i]
    linarith only [x,e.early]
  rw [div_le_iff₀ i]
  linarith only [y,e.late]

end Rates
end Ruler170.Localization

open Ruler170.Localization.Rates
#check @Eight.mk
#check @Eight.core
#print axioms short_cross
#print axioms Eight.payment_short
#print axioms Eight.extra_le
#print axioms Eight.core
