module

public import Profiles.SineRotation
public import Profiles.Fourier
import all Histogram

/-! # The modulus of the first frequency, without fixing its phase -/
@[expose] public section
open Real MeasureTheory Finset SparseRulers SparseRulers.Histogram SparseRulers.Profiles
open scoped NNReal
namespace Ruler170.Example
open Rotation

private theorem si (r : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ sin (r*x)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_sin_le_one _

private theorem sine_cells {m : ℕ} (a : Fin m → ℕ) :
    t 1 * (∫ x, sin (t 1*x) ∂withAtom a width fixed scaleV) =
      (∑ i, (a i:ℝ) * dropCos i.val) / 100000 := by
  have cell (i : ℕ) :
      t 1 * (∫ x, sin (t 1*x) ∂strip width i) = dropCos i := by
    unfold strip seg
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le
      (le_add_of_nonneg_right width_pos.le),←smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left sin,integral_sin]
    unfold dropCos t width
    push_cast
    ring_nf
  have sum : t 1 * (∫ x, sin (t 1*x) ∂base (siteOf a) width) =
      ∑ i, (a i:ℝ) * dropCos i.val := by
    rw [base,integral_finsetSum_measure (fun i _ ↦ si _ _),mul_sum]
    simp_rw [cell]
    unfold IntegerSeries.Copies siteOf
    rw [Fintype.sum_sigma]
    simp [nsmul_eq_mul]
  unfold withAtom
  rw [integral_add_measure (si _ _) (si _ _),
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac,
    NNReal.smul_def,NNReal.smul_def,smul_eq_mul,smul_eq_mul,mul_zero,
    sin_zero,mul_zero,zero_add,mul_left_comm,sum,val_scale]
  ring

theorem sine_at : t 1 * sineMode (t 1) = sineSum 256 / 100000 := by
  have he := sine_cells weights
  have he' : (∑ i, (weights i:ℝ)*dropCos i.val) = sineSum 256 :=
    Fin.sum_univ_eq_sum_range (fun i ↦ (v i:ℝ)*dropCos i) _
  rw [he'] at he
  exact he

private theorem carrier {m : ℕ} (a : Fin m → ℕ) (hm : (m:ℝ)*width=1) :
    ∀ᵐ x ∂withAtom a width fixed scaleV, x ∈ Set.Icc (0:ℝ) 1 := by
  apply ae_iff.mpr
  have hh := support_base a hm width_pos.le (r:=0)
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) width_pos.le)
  change withAtom a width fixed scaleV (Set.Icc (0:ℝ) 1)ᶜ = 0
  simp [withAtom,hh]

private theorem sine_lip_aux (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ha : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) (hw : μ.real Set.univ ≤ 2) (r s : ℝ) :
    |(∫ x, sin (r*x) ∂μ) - (∫ x, sin (s*x) ∂μ)| ≤ |r-s| * 2 := by
  rw [←integral_sub (si _ _) (si _ _),←Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs]
  apply (abs_sin_sub_sin_le (r*x) (s*x)).trans
  rw [←sub_mul,abs_mul,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hx.2

theorem sine_lip (r s : ℝ) : |sineMode r - sineMode s| ≤ |r-s| * 2 := by
  have hw : (law : Measure ℝ).real Set.univ ≤ 2 := by
    change (law.mass:ℝ) ≤ 2
    rw [law_mass]
    norm_num
  exact sine_lip_aux (law : Measure ℝ) (carrier weights (by norm_num [width])) hw r s

theorem sine_small {θ : ℝ} (h : BestAngle θ) :
    |sineMode θ| < 18/1000 := by
  obtain ⟨hl,hu⟩ := certified_sine
  obtain ⟨ha,hb⟩ := t_window (k:=1) le_rfl (by decide)
  norm_num at ha hb
  obtain ⟨hc,hd⟩ := angle_window h
  have hn : |θ - t 1| ≤ 4/1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : |sineMode θ - sineMode (t 1)| ≤ 8/1000 := by
    linarith only [sine_lip θ (t 1),hn]
  have ht : 0 < t 1 := by linarith only [ha]
  have hp : 0*(t 1) < sineMode (t 1)*(t 1) := by linarith only [hl,sine_at]
  have hq : sineMode (t 1)*(t 1) < 1/100*(t 1) := by linarith only [hu,sine_at,ha]
  obtain ⟨hm,hk⟩ := abs_le.mp he
  exact abs_lt.mpr ⟨by linarith only [hm,lt_of_mul_lt_mul_right hp ht.le],
    by linarith only [hk,lt_of_mul_lt_mul_right hq ht.le]⟩

noncomputable def powerAt (r : ℝ) := mode r^2 + sineMode r^2

theorem first_small {θ : ℝ} (h : BestAngle θ) :
    powerAt θ < (30/1000:ℝ)^2 := by
  obtain ⟨hl,hu,_⟩ := moments h
  have h1 : |mode θ| < 23/1000 := abs_lt.mpr ⟨by linarith,hu⟩
  have h2 := sine_small h
  unfold powerAt
  nlinarith only [sq_lt_sq.mpr (lt_of_lt_of_le h1 (le_abs_self _)),
    sq_lt_sq.mpr (lt_of_lt_of_le h2 (le_abs_self _))]

end Ruler170.Example
#print axioms Ruler170.Example.first_small
