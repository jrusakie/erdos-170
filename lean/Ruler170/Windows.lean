module

public import Ruler170.Dual

/-!
# Windows of the initial cluster

All integrals and masses in this file concern the original measure.
In particular the variance is computed about its own mean. The point 1/20
is outside the cluster and is included in the other factor of the product.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section

namespace Ruler170.Windows
open Reduction Ruler170.Dual

def front (μ : Measure ℝ) := μ.restrict (Ico 0 (1/20))
def back (μ : Measure ℝ) := μ.restrict (Icc (1/20) 1)
def second (μ : Measure ℝ) (c : ℝ) := ∫ x, (x-c)^2 ∂front μ
def count (μ : Measure ℝ) (u : ℝ) := (front μ).real (Ici u)
def probability (μ : Measure ℝ) (u : ℝ) := count μ u / initial μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

instance : IsFiniteMeasure (front μ) := by unfold front; infer_instance
instance : IsFiniteMeasure (back μ) := by unfold back; infer_instance

theorem front_mass (μ : Measure ℝ) : (front μ).real univ = initial μ :=
  measureReal_restrict_apply_univ _

theorem count_le (μ : Measure ℝ) [IsFiniteMeasure μ] {r t : ℝ} (h : r ≤ t) :
    count μ t ≤ μ.real (Icc r 0.16) := by
  rw [count,front,measureReal_restrict_apply measurableSet_Ici]
  exact measureReal_mono fun x p ↦ ⟨le_trans h p.1,by linarith [p.2.2]⟩

theorem second_int (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun x ↦ (x-c)^2) (front μ) := by
  have hc : Continuous (fun x ↦ (x-c)^2) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem second_nonneg (μ : Measure ℝ) (c : ℝ) : 0 ≤ second μ c :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem variance_nonneg (μ : Measure ℝ) : 0 ≤ variance μ :=
  div_nonneg (second_nonneg μ _) measureReal_nonneg

theorem about_mean (ha : 0 < initial μ) (c : ℝ) :
    second μ c = second μ (centre μ) + initial μ*(centre μ-c)^2 := by
  let L := front μ
  let r := fun t ↦ t-centre μ
  have i : Integrable (fun t ↦ t) L :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have ir : Integrable r L := i.sub (integrable_const _)
  have m : (∫ t, r t ∂L) = 0 := by
    unfold r
    rw [integral_sub i (integrable_const _),integral_const,smul_eq_mul,front_mass,
      centre,mul_div_cancel₀ _ ha.ne']
    exact sub_self _
  have h : (fun t ↦ (t-c)^2) =
      fun t ↦ (t-centre μ)^2 + (2*(centre μ-c))*r t + (centre μ-c)^2 := by
    funext t
    unfold r
    ring
  unfold second
  have j := ir.const_mul (2*(centre μ-c))
  have i2 := second_int μ (centre μ)
  have hj : Integrable (fun t ↦ (t-centre μ)^2 + (2*(centre μ-c))*r t) (front μ) := i2.add j
  change (∫ t, (t-c)^2 ∂L) = (∫ t, (t-centre μ)^2 ∂L) + _
  rw [h,integral_add hj (integrable_const _),
    integral_add i2 j,integral_const_mul,m,
    integral_const,smul_eq_mul,front_mass,mul_zero,add_zero]

theorem variance_le (ha : 0 < initial μ) (c : ℝ) :
    variance μ ≤ second μ c / initial μ := by
  rw [about_mean ha c]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg ha.le (sq_nonneg _))) ha.le

theorem chebyshev (μ : Measure ℝ) [IsFiniteMeasure μ] {c t : ℝ} (hc : c < t) :
    count μ t*(t-c)^2 ≤ second μ c := by
  let F := (Ici t).indicator (fun _ ↦ (t-c)^2)
  have i : Integrable F (front μ) :=
    (integrable_const _).indicator measurableSet_Ici
  have e : (∫ x, F x ∂front μ) = count μ t * (t-c)^2 :=
    integral_indicator_const _ measurableSet_Ici
  rw [← e]
  refine integral_mono i (second_int μ c) fun x ↦ ?_
  by_cases hx : x ∈ Ici t
  · rw [show F x = _ from indicator_of_mem hx (fun _ ↦ (t-c)^2)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hc.le) (sub_le_sub_right (show t ≤ x from hx) c) 2
  rw [show F x = 0 from indicator_of_notMem hx _]
  exact sq_nonneg _

theorem tail (ha : 0 < initial μ) {c t : ℝ} (hc : c < t) :
    probability μ t ≤ (second μ c / initial μ)/(t-c)^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hc)),probability,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (chebyshev _ hc) ha.le

theorem mean_nonneg (μ : Measure ℝ) : 0 ≤ centre μ := by
  unfold centre
  refine div_nonneg (integral_nonneg_of_ae ?_) measureReal_nonneg
  exact (ae_restrict_mem measurableSet_Ico).mono fun _ h ↦ h.1

theorem support (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂(front μ).prod (back μ), z.1 ∈ Ico (0:ℝ) (1/20) ∧ z.2 ∈ Icc (1/20:ℝ) 1 := by
  have L : ∀ᵐ x ∂front μ, x ∈ Ico (0:ℝ) (1/20) := ae_restrict_mem measurableSet_Ico
  have R : ∀ᵐ y ∂back μ, y ∈ Icc (1/20:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact (quasiMeasurePreserving_fst.ae L).and (quasiMeasurePreserving_snd.ae R)

theorem cover {S : Set ℝ} (hs : MeasurableSet S) {T : Set (ℝ × ℝ)}
    (h : ∀ x ∈ Ico (0:ℝ) (1/20), ∀ y ∈ Icc (1/20:ℝ) 1, y-x ∈ S → (x,y) ∈ T) :
    (cross μ).real S ≤ ((front μ).prod (back μ)).real T := by
  rw [cross,measureReal_def,map_apply (by fun_prop) hs,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [support μ] with z hz
  exact h z.1 hz.1 z.2 hz.2

theorem small (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (cross μ).real (Ioo 0 0.02) ≤ count μ 0.03 * μ.real (Icc 0.05 0.16) := by
  have hb : (back μ).real (Icc 0.05 0.16) = μ.real (Icc 0.05 0.16) := by
    rw [back,measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc (by norm_num) (by norm_num))]
  rw [← hb,count,← measureReal_prod_prod]
  apply cover measurableSet_Ioo
  intro x hx y hy d
  exact ⟨show 0.03 ≤ x by linarith [d.2,hy.1],
    ⟨by linarith [hy.1],by linarith [d.2,hx.2]⟩⟩

theorem pay_small (ha : 0 < initial μ) (h : centre μ < 0.03) :
    (cross μ).real (Ioo 0 0.02)/initial μ ≤
      variance μ * (μ.real (Icc 0.05 0.16)/(0.03-centre μ)^2) := by
  have H := mul_le_mul_of_nonneg_right (tail ha h)
    (show 0 ≤ μ.real (Icc 0.05 0.16) from measureReal_nonneg)
  unfold probability at H
  rw [div_mul_eq_mul_div] at H
  refine (div_le_div_of_nonneg_right (small μ) ha.le).trans (H.trans_eq ?_)
  change (variance μ / _) * _ = _
  ring

end Ruler170.Windows
#print axioms Ruler170.Windows.about_mean
#print axioms Ruler170.Windows.pay_small
