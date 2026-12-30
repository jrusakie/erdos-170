module

public import Ruler170.Flip
public import Ruler170.Deviation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Signed densities and the pairing with bounded Borel tests
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

namespace Ruler170.Borel

def plus (f : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

theorem finite {f : ℝ → ℝ} (hf : Integrable f) : IsFiniteMeasure (plus f) :=
  isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral

def signed (f : ℝ → ℝ) (hf : Integrable f) : X :=
  @lift (plus f) (finite hf) - @lift (plus (-f)) (finite hf.neg)

theorem product {f : ℝ → ℝ} (hf : Integrable f) (q : Test) :
    Integrable (fun x ↦ f x * q.val x) := by
  obtain ⟨C,c⟩ := (good q).bdd
  exact hf.mul_bdd (c := C) (good q).meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (c x))

theorem positive_read (f : ℝ → ℝ) (hf : Integrable f) (q : Test) :
    read q (@lift (plus f) (finite hf)) = ∫ t, max (f t) 0 * q.val t := by
  rw [evaluate,plus,integral_withDensity_eq_integral_toReal_smul₀
    hf.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]

theorem signed_read (f : ℝ → ℝ) (hf : Integrable f) (q : Test) :
    read q (signed f hf) = ∫ t, f t * q.val t := by
  rw [signed,_root_.map_sub (read q) (@lift (plus f) (finite hf)) (@lift (plus (-f)) (finite hf.neg)),
    positive_read f hf,positive_read (-f) hf.neg]
  simp only [Pi.neg_apply]
  rw [← integral_sub (product hf.pos_part q) (product hf.neg_part q)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [← sub_mul]
  rcases le_total 0 (f t) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,zero_sub,neg_neg]

theorem signed_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    signed (f-g) (hf.sub hg) = signed f hf - signed g hg := by
  refine detect fun q ↦ ?_
  rw [_root_.map_sub (read q) (signed f hf) (signed g hg),signed_read,signed_read,
    signed_read,← integral_sub (product hf q) (product hg q)]
  simp only [Pi.sub_apply,sub_mul]

theorem signed_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    signed (f+g) (hf.add hg) = signed f hf + signed g hg := by
  refine detect fun q ↦ ?_
  rw [_root_.map_add (read q) (signed f hf) (signed g hg),signed_read,signed_read,
    signed_read,← integral_add (product hf q) (product hg q)]
  simp only [Pi.add_apply,add_mul]

theorem signed_smul {f : ℝ → ℝ} (hf : Integrable f) (c : ℝ) :
    signed (c • f) (hf.const_mul c) = c • signed f hf := by
  refine detect fun q ↦ ?_
  rw [(read q).map_smul,signed_read,signed_read]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem total_signed (f : ℝ → ℝ) (hf : Integrable f) :
    total (signed f hf) = ∫ t, f t := by
  rw [total,signed_read]
  simp

theorem positive_eq {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) :
    signed f hf = @lift (plus f) (finite hf) := by
  refine detect fun q ↦ ?_
  rw [signed_read,positive_read f hf]
  simp only [max_eq_left (hn _)]

theorem plus_ae {f : ℝ → ℝ} (hf : Measurable f) {s : Set ℝ}
    (hs : ∀ t, t ∉ s → f t = 0) : ∀ᵐ t ∂plus f, t ∈ s := by
  rw [plus,ae_withDensity_iff hf.ennreal_ofReal]
  filter_upwards with t ht
  by_contra h
  exact ht (by simp [hs t h])

theorem clipped_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : 0 < Reduction.initial μ)
    (b : ℝ) :
    signed (Split.density μ b) (Split.bounded ha b).integrable =
      (1/Reduction.initial μ) • lift (Ruler170.Dual.clipped μ b) := by
  have E : plus (Split.density μ b) =
      (1/Reduction.initial μ).toNNReal • Ruler170.Dual.clipped μ b := by
    ext s hs
    have fin := finite (Split.bounded ha b).integrable
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [← measureReal_def,← measureReal_def,measureReal_nnreal_smul_apply,Real.coe_toNNReal _
      (by positivity),one_div,inv_mul_eq_div,← Split.read μ b hs]
    rw [measureReal_def,plus,withDensity_apply _ hs,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun t ↦ (Split.limits ha b t).1))
      (Split.bounded ha b).meas.aestronglyMeasurable]
  rw [positive_eq _ (fun t ↦ (Split.limits ha b t).1),← scale _ (by positivity : 0 ≤ 1/Reduction.initial μ)]
  congr 1

end Ruler170.Borel
#print axioms Ruler170.Borel.signed_read
#print axioms Ruler170.Borel.clipped_eq
