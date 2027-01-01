module

public import Ruler170.DriftMoment

/-! Tarifas sin el centro de la ventana ni el del segundo momento. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

theorem price {y δ p : ℝ} (hd : 0 ≤ δ)
    (a : 0.0000163*y^2 ≤ (0.86*0.0000163+0.14*δ)*(y^2-δ)) :
    δ*(0.0000163-0.14*p^2) ≤ 0.0000163*((y-p)^2-0.14*p^2) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 0.86*0.0000163+0.14*δ)
  linarith only [sq_nonneg ((0.86*0.0000163+0.14*δ)*p-0.0000163*y),a]

theorem remove_centre {v q y δ p : ℝ} (v0 : v ≤ 0.00001622) (q0 : 0 ≤ q)
    (pv : 0.14*p^2 ≤ v)
    (z : 0.14*p^2 + q*((y-p)^2-0.14*p^2) ≤ v)
    (hd : 0 ≤ δ) (a : 0.0000163*y^2 ≤ (0.86*0.0000163+0.14*δ)*(y^2-δ)) :
    q*δ ≤ v := by
  apply le_of_mul_le_mul_right _ (show 0 < 0.0000163-0.14*p^2 by linarith only [v0,pv])
  linarith only [z, mul_le_mul_of_nonneg_left (price (p := p) hd a) q0,
    mul_le_mul_of_nonneg_right (show v ≤ 0.0000163 by linarith only [v0]) (sq_nonneg p)]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ) (fl : Late μ)
    (h : 0 < initial μ) (v : variance μ ≤ 0.00001622)
include hf fl h v

theorem uniform {δ y : ℝ} (hy : 0.01077 ≤ y) (hd : 0 ≤ δ)
    (s : δ ≤ (y-0.0017)^2) (a : 0.0000163*y^2 ≤ (0.86*0.0000163+0.14*δ)*(y^2-δ)) :
    probability μ y * δ ≤ variance μ := by
  have q : 0 ≤ probability μ y := div_nonneg measureReal_nonneg h.le
  rcases le_total (centre μ) 0.0017 with p|p
  · have e : centre μ < y := by linarith only [p,hy]
    refine le_trans (mul_le_mul_of_nonneg_left (s.trans ?_) q)
      ((le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr e))).mp (Windows.tail h e))
    exact pow_le_pow_left₀ (by linarith only [hy]) (by linarith only [p]) 2
  have k := (mean_limit hf fl h v).le.trans hy
  exact remove_centre v q (mean_cost hf fl h p) (moment hf fl h p (centre_cap h) k) hd a

theorem three : probability μ 0.03 * 0.00078 ≤ variance μ :=
  uniform hf fl h v (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem eighteen : probability μ (0.18-edge) ≤ 3750 * variance μ := by
  have a := uniform hf fl h v (δ := 1/3750) (y := 0.18-edge)
    (by norm_num [edge]) (by norm_num) (by norm_num [edge]) (by norm_num [edge])
  linarith only [a]

theorem twenty : probability μ (0.20-edge) ≤ 690 * variance μ := by
  have a := uniform hf fl h v (δ := 1/690) (y := 0.20-edge)
    (by norm_num [edge]) (by norm_num) (by norm_num [edge]) (by norm_num [edge])
  linarith only [a]

theorem short (g : μ.real (Icc 0.05 0.18) ≤ 0.004416) :
    (Ruler170.Dual.cross μ).real (Ioo 0 0.02) / initial μ ≤ 5.70 * variance μ := by
  have a : μ.real (Icc 0.05 0.07) ≤ 0.004416 :=
    (measureReal_mono (Icc_subset_Icc_right (by norm_num))).trans g
  have c := mul_le_mul_of_nonneg_left a
    (show 0 ≤ probability μ 0.03 from div_nonneg measureReal_nonneg h.le)
  unfold probability at c
  rw [div_mul_eq_mul_div] at c
  have e := (div_le_div_of_nonneg_right (Rates.short_cross μ) h.le).trans c
  have z := three hf fl h v
  unfold probability at z
  linarith only [z,e,variance_nonneg μ]

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @uniform
#check @short
#print axioms three
#print axioms eighteen
#print axioms twenty
#print axioms short
