module

public import Ruler170.SpillTier

/-! Estimaciones de la fuente exacta y de su promedio para la interacción del exceso. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

theorem average_upper {k : Tilt} {f : Test} {x a : ℝ}
    (h : ∀ z ∈ Icc (-0.11:ℝ) 0.11, f.val (x-z) ≤ a) : (mean k.K f).val x ≤ a := by
  rw [mean_apply]
  have e := integral_mono_ae (mean_int k.K f x) (integrable_const a) (k.band.mono h)
  simpa only [integral_const,probReal_univ,one_smul] using e

theorem tilted_upper {k : Tilt} {f : Test} {x a : ℝ} (p : 0 ≤ a)
    (h : ∀ z ∈ Icc (-0.11:ℝ) 0.11, f.val (x-z) ≤ a) : (mean k.H f).val x ≤ 1.3*a := by
  rw [mean_apply]
  have e := integral_mono_ae (mean_int k.H f x) (integrable_const a) (k.support.mono h)
  have r := integral_mono_measure k.dom
    (ae_of_all _ (fun _ ↦ p)) (integrable_const a)
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at r
  exact e.trans (by simpa using r)

variable {A : Axes} {Z : Test} {u : Front} (d : Domain (exactSource A Z) u)

include d

theorem begin_bound : 0.16019 ≤ u.b ∧ u.b ≤ 0.1602 := by
  obtain ⟨w,S⟩ := d.stationary
  have E := (Enclose.verified_residuals.narrow.toTables.arc.locate S).2.2
  unfold Stationary.b₀ at E
  constructor <;> linarith only [E.1,E.2.1]

theorem w_bound {x : ℝ} (h : |x| ≤ 1) : u.W.val x ≤ 1.35 := by
  obtain ⟨w,S⟩ := d.stationary
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change S.extension.val x ≤ _
  rw [S.extension_agrees x h]
  exact (S.w_box _).2

theorem y_bounds : ResponseBounds u.b u.Y := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  rw [exactSource_eq A Z S P] at d
  rw [d.second]
  exact S.answerY_bounds P chosen_table.core chosen_table.boxes

theorem beta_cap : |u.β| ≤ 0.006212 := by
  exact abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩

theorem shape_cap (x : ℝ) : u.shape.val x ≤ 1.633 := by
  obtain ⟨w,S⟩ := d.stationary
  have e := mul_le_mul (beta_cap d) (S.p_top d.variation x) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at e
  change u.h x + u.β*u.p x ≤ _
  linarith only [S.h_top x,(abs_le.mp e).2]

theorem U_cap (k : Tilt) {t : ℝ} (l : -0.89 ≤ t) (h : t ≤ 0.89) :
    (u.U k).val t ≤ 1.35 := by
  apply average_upper
  intro z hz
  exact w_bound d (abs_le.mpr ⟨by linarith only [l,hz.2],by linarith only [h,hz.1]⟩)

theorem Z_cap (k : Tilt) {t : ℝ} (h : t ≤ 0.89) : |(u.Z k).val t| ≤ 7 := by
  have E := y_bounds d
  have a (z : ℝ) (hz : z ∈ Icc (-0.11:ℝ) 0.11) : |u.Y.val (t-z)| ≤ 7 := by
    rcases le_or_gt u.b (t-z) with q|q
    · exact E.size _ ⟨q,by linarith only [h,hz.1]⟩
    rw [E.left _ q]
    norm_num
  rw [abs_le]
  refine ⟨?_,average_upper (fun z hz ↦ (abs_le.mp (a z hz)).2)⟩
  have T : (mean k.K ((-1:ℝ) • u.Y)).val t ≤ 7 := by
    apply average_upper
    intro z hz
    rw [scale_val]
    linarith only [(abs_le.mp (a z hz)).1]
  rw [Means.smul,scale_val] at T
  unfold Front.Z
  linarith only [T]

theorem loss_zero (k : Tilt) {t : ℝ} (h : t ≤ 0.05) : (u.loss k).val t = 0 := by
  have b := (begin_bound d).1
  have h₁ : (u.low k).val t = 0 := by
    rw [Front.low,mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [k.support] with z hz
    have q : t-z ∉ Icc u.b 1 := fun e ↦ by linarith only [b,h,hz.1,e.1]
    change mask u.b (t-z) * u.shape.val (t-z) = 0
    rw [mask,indicator_of_notMem q,zero_mul]
  have h₂ : (u.Z k).val t = 0 := by
    rw [Front.Z,mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [k.band] with z hz
    exact (y_bounds d).left _ (by linarith only [b,h,hz.1])
  rw [Front.loss,sub_val,scale_val,h₁,h₂,mul_zero,sub_zero]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @tilted_upper
#check @begin_bound
#check @shape_cap
#check @U_cap
#check @Z_cap
#check @loss_zero
#print axioms tilted_upper
#print axioms begin_bound
#print axioms shape_cap
#print axioms U_cap
#print axioms Z_cap
#print axioms loss_zero
