module

public import Ruler170.Bilinear
public import Ruler170.Rectangles
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two measures of the localization problem

The waste is pushed forward by the absolute value map. In particular
there is one copy of its atom at zero and two copies of each positive
lag. The real and imaginary parts are centered at one half.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers Ruler170.Dual Ruler170.Borel

def fold (μ : Measure ℝ) := (slack μ).map (fun t ↦ |t|)
def c (t x : ℝ) := cos (t*(x-1/2))
def d (t x : ℝ) := sin (t*(x-1/2))
def re (μ : Measure ℝ) (t : ℝ) := ∫ x, c t x ∂μ
def im (μ : Measure ℝ) (t : ℝ) := ∫ x, d t x ∂μ
def power (μ : Measure ℝ) (t : ℝ) := re μ t ^ 2 + im μ t ^ 2
def box (t : ℝ) := if t = 0 then 2 else 2*sin t/t
def score (t x : ℝ) := cos (t*x)
def loss (t x : ℝ) := 1-score t x

theorem good_c (t : ℝ) : Good (c t) :=
  ⟨by unfold c; fun_prop,1,fun x ↦ abs_cos_le_one _⟩
theorem good_d (t : ℝ) : Good (d t) :=
  ⟨by unfold d; fun_prop,1,fun x ↦ abs_sin_le_one _⟩
theorem good_score (t : ℝ) : Good (score t) :=
  ⟨by unfold score; fun_prop,1,fun x ↦ abs_cos_le_one _⟩
theorem good_loss (t : ℝ) : Good (loss t) := (Good.const 1).sub (good_score t)

theorem loss_nonneg (t x : ℝ) : 0 ≤ loss t x := sub_nonneg.mpr (cos_le_one _)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

instance : IsFiniteMeasure (fold μ) := by unfold fold; infer_instance

omit [IsFiniteMeasure μ] in
theorem supported (hf : Feasible μ) : ∀ᵐ t ∂fold μ, t ∈ Icc (0:ℝ) 1 := by
  apply (ae_map_iff (by fun_prop : Measurable (fun t : ℝ ↦ |t|)).aemeasurable (by exact measurableSet_Icc)).mpr
  filter_upwards [slack_support hf] with x hx
  exact ⟨abs_nonneg _,abs_le.mpr hx⟩

theorem even (hf : Feasible μ) {t : ℝ} (p : 0 < t) :
    (fold μ).real (Icc t 1) = Windows.waste μ t := by
  have E : (fun x : ℝ ↦ |x|) ⁻¹' Icc t 1 = Icc t 1 ∪ (Neg.neg ⁻¹' Icc t 1) := by
    ext x
    simp only [mem_preimage,mem_union,mem_Icc]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact or_iff_left (by rintro ⟨a,_⟩; linarith)
        |>.symm
    rw [abs_of_nonpos h]
    exact (or_iff_right (by rintro ⟨a,_⟩; linarith)).symm
  have D : Disjoint (Icc t 1) (Neg.neg ⁻¹' Icc t 1) := by
    apply disjoint_left.mpr
    intro x h g
    change -x ∈ Icc t 1 at g
    linarith [h.1,g.1]
  have F : (slack μ).real (Neg.neg ⁻¹' Icc t 1) = (slack μ).real (Icc t 1) := by
    rw [measureReal_def,← map_apply measurable_neg measurableSet_Icc,slack_even hf]
    rfl
  rw [fold,measureReal_def,map_apply (by fun_prop) measurableSet_Icc,E,← measureReal_def,
    measureReal_union D (measurable_neg measurableSet_Icc),F,Windows.waste,two_mul]

theorem real_power (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (∫ x, score t x ∂correlation μ) = power μ t := by
  have i := (good_c t).integrable μ
  have j := (good_d t).integrable μ
  have eq (x y : ℝ) : score t (y-x) = c t y * c t x + d t y * d t x := by
    unfold score c d
    rw [show t*(y-x) = t*(y-1/2) - t*(x-1/2) by ring,cos_sub]
  rw [correlation,integral_map (by fun_prop) (good_score t).meas.aestronglyMeasurable,
    integral_prod _ (Ruler170.Borel.integrable μ μ ⟨_,good_score t⟩)]
  have step (x : ℝ) : (∫ y, score t (y-x) ∂μ) = re μ t * c t x + im μ t * d t x := by
    simp_rw [eq]
    rw [integral_add (i.mul_const _) (j.mul_const _),integral_mul_const,integral_mul_const]
    rfl
  simp_rw [step]
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul]
  unfold power re im
  ring

theorem interval (t : ℝ) : (∫ x in Icc (-1:ℝ) 1, score t x) = box t := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  unfold box score
  split_ifs with h
  · simp [h]
    norm_num
  rw [intervalIntegral.integral_comp_mul_left cos h,integral_cos,mul_one,mul_neg_one,sin_neg,
    smul_eq_mul]
  ring

theorem exact_power (hf : Feasible μ) (t : ℝ) :
    power μ t = box t + ∫ x, score t x ∂fold μ := by
  have E (x : ℝ) : score t |x| = score t x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,score,mul_neg,cos_neg]
    rfl
  rw [← real_power,← balance hf,integral_add_measure ((good_score t).integrable _)
    ((good_score t).integrable _),interval,fold,
    integral_map (by fun_prop) (good_score t).meas.aestronglyMeasurable]
  simp_rw [E]
  exact add_comm _ _

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.exact_power
