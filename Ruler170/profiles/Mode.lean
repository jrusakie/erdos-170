module

public import Profiles.RotIdentity
public import Profiles.Arc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Histogram

/-! # Exact cosine moments of the law at the three nearby frequencies -/
@[expose] public section
open Real MeasureTheory Finset SparseRulers SparseRulers.Histogram SparseRulers.Profiles
open scoped NNReal
namespace Ruler170.Example
open Rotation

noncomputable def cosTest (t : ℝ) (x : ℝ) := cos (t*x)
noncomputable def mode (t : ℝ) := ∫ x, cosTest t x ∂(law : Measure ℝ)

theorem ct_integrable (t : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (cosTest t) μ := by
  refine (integrable_const (1:ℝ)).mono' (by unfold cosTest; fun_prop) ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _

private theorem parts {m : ℕ} (a : Fin m → ℕ) (t : ℝ) :
    (∫ x, cosTest t x ∂withAtom a width fixed scaleV) =
      (fixed:ℝ) + (scaleV:ℝ) * ∫ x, cosTest t x ∂base (siteOf a) width := by
  unfold withAtom
  rw [integral_add_measure (ct_integrable _ _) (ct_integrable _ _),
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac,
    NNReal.smul_def,NNReal.smul_def,smul_eq_mul,smul_eq_mul]
  simp [cosTest]

private theorem cell (k i : ℕ) :
    t k * (∫ x, cosTest (t k) x ∂strip width i) = rise k i := by
  unfold strip seg cosTest
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le
    (le_add_of_nonneg_right width_pos.le),←smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left cos,integral_cos]
  unfold rise t width
  push_cast
  ring_nf

private theorem sum_cells {m : ℕ} (a : Fin m → ℕ) (k : ℕ) :
    t k * (∫ x, cosTest (t k) x ∂base (siteOf a) width) =
      ∑ i, (a i:ℝ) * rise k i.val := by
  rw [base,integral_finsetSum_measure (fun i _ ↦ ct_integrable _ _),mul_sum]
  simp_rw [cell]
  unfold IntegerSeries.Copies siteOf
  rw [Fintype.sum_sigma]
  simp [nsmul_eq_mul]

theorem exact_at (k : ℕ) :
    (mode (t k) - 3133/5000) * t k = quadrature k 256 / 100000 := by
  have hp := parts weights (t k)
  change mode (t k) = _ at hp
  rw [hp,val_fixed,val_scale,add_sub_cancel_left,mul_assoc,mul_comm _ (t k),sum_cells]
  have e : (∑ i, (weights i:ℝ)*rise k i.val) = quadrature k 256 :=
    Fin.sum_univ_eq_sum_range (fun i ↦ (v i:ℝ)*rise k i) _
  rw [e]; ring

private theorem lip_base {m : ℕ} (a : Fin m → ℕ) (hm : (m:ℝ)*width=1) (r s : ℝ) :
    |(∫ x, cosTest r x ∂base (siteOf a) width) -
      (∫ x, cosTest s x ∂base (siteOf a) width)| ≤
        |r-s| * (base (siteOf a) width).real Set.univ := by
  let μ := base (siteOf a) width
  have ha : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1 :=
    ae_iff.mpr (support_base a hm width_pos.le (r:=0) (fun _ _ ↦ mul_nonneg
      (Nat.cast_nonneg _) width_pos.le))
  rw [←integral_sub (ct_integrable _ _) (ct_integrable _ _),←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs]
  apply (abs_cos_sub_cos_le (r*x) (s*x)).trans
  rw [←sub_mul,abs_mul,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hx.2

private theorem scaled_lip {m : ℕ} (a : Fin m → ℕ) (hm : (m:ℝ)*width=1)
    (hs : ∑ i, a i = 23964404) (r s : ℝ) :
    |(∫ x, cosTest r x ∂withAtom a width fixed scaleV) -
      (∫ x, cosTest s x ∂withAtom a width fixed scaleV)| ≤ |r-s| := by
  have hw := withAtom_mass a width_pos.le fixed scaleV
  rw [hs,withAtom,measureReal_add_apply,measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply] at hw
  have hm' : (scaleV:ℝ) * (base (siteOf a) width).real Set.univ ≤ 1 := by
    simp only [measureReal_def,Measure.dirac_apply_of_mem (Set.mem_univ _),
      ENNReal.toReal_one,mul_one] at hw ⊢
    rw [val_scale,width] at hw ⊢
    linarith
  rw [parts,parts,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg scaleV.coe_nonneg]
  apply (mul_le_mul_of_nonneg_left (lip_base a hm r s) scaleV.coe_nonneg).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) hm'

theorem mode_lip (r s : ℝ) : |mode r-mode s| ≤ |r-s| :=
  scaled_lip weights (by norm_num [width]) ((Fin.sum_univ_eq_sum_range v 256).trans total) r s
end Ruler170.Example
#print axioms Ruler170.Example.exact_at
#print axioms Ruler170.Example.mode_lip
