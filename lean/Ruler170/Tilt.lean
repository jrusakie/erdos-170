module

public import Ruler170.Corners

/-!
# K1 as a domination between positive measures

The tilted measure has density exp(2z) K_lambda(z) in the continuous case.
For a point mass it is again the point mass. The two measures already
include mixture weights, so only their sum needs to have the specified sign.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped NNReal
noncomputable section

namespace Ruler170.Borel

def mean (k : Measure ℝ) [IsFiniteMeasure k] (f : Test) := right (lift k) f

theorem mean_apply (k : Measure ℝ) [IsFiniteMeasure k] (f : Test) (t : ℝ) :
    (mean k f).val t = ∫ z, f.val (t-z) ∂k := by
  change (∫ z, f.val (-(z-t)) ∂k) = _
  simp only [neg_sub]

theorem mean_at_zero (f : Test) : mean (dirac 0) f = f := by
  apply Subtype.ext
  funext t
  rw [mean_apply,integral_dirac,sub_zero]

theorem mean_int (k : Measure ℝ) [IsFiniteMeasure k] (f : Test) (t : ℝ) :
    Integrable (fun z ↦ f.val (t-z)) k :=
  ((good f).comp (measurable_const.sub measurable_id)).integrable k

structure Tilt where
  K : Measure ℝ
  law : IsProbabilityMeasure K
  symm : K.map Neg.neg = K
  band : ∀ᵐ z ∂K, z ∈ Icc (-0.11:ℝ) 0.11
  H : Measure ℝ
  dom : H ≤ (1.3:ℝ≥0) • K

attribute [instance] Tilt.law

namespace Tilt
variable (k : Tilt) {s : Setting}

instance finite : IsFiniteMeasure k.H := isFiniteMeasure_of_le _ k.dom

theorem support : ∀ᵐ z ∂k.H, z ∈ Icc (-0.11:ℝ) 0.11 :=
  ae_mono k.dom (ae_smul_measure k.band _)

theorem even (f : Test) (hf : ∀ t, f.val (-t) = f.val t) (t : ℝ) :
    (mean k.K f).val (-t) = (mean k.K f).val t := by
  have E := integral_map (μ := k.K) measurable_neg.aemeasurable
    ((good f).meas.comp (measurable_const.sub measurable_id) :
      Measurable fun z ↦ f.val (-t-z)).aestronglyMeasurable
  rw [k.symm] at E
  change (∫ z, f.val (-t-z) ∂k.K) = ∫ z, f.val (-t- -z) ∂k.K at E
  rw [mean_apply,mean_apply,E]
  apply integral_congr_ae
  filter_upwards with z
  rw [show -t- -z = -(t-z) by ring, hf]

theorem zero (w : Corners s) (t : ℝ) (ht : t ∈ Icc (-(1/20:ℝ)) (1/20)) :
    (mean k.K w.W).val t = 0 := by
  rw [mean_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [k.band] with z hz
  have b : 0.160103 ≤ s.b := s.sol.1.start.1
  exact w.leftW _ (abs_lt.mpr ⟨by linarith only [b,ht.1,hz.2],by linarith only [b,ht.2,hz.1]⟩)

theorem off (w : Corners s) (t : ℝ) (ht : t ≤ 1/20) :
    (mean k.H s.sourceTest).val t + s.β * (mean k.K w.Y).val t = 0 := by
  have b : 0.160103 ≤ s.b := s.sol.1.start.1
  have l : (mean k.H s.sourceTest).val t = 0 := by
    rw [mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [k.support] with z hz
    exact s.source_piece.off _ (fun h ↦ by linarith only [ht,hz.1,b,h.1])
  have y : (mean k.K w.Y).val t = 0 := by
    rw [mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [k.band] with z hz
    exact w.leftY _ (by linarith only [ht,hz.1,b])
  rw [l,y,mul_zero,add_zero]

theorem comparison (s : Setting) (t : ℝ) :
    (mean k.H s.sourceTest).val t ≤ 1.3*(mean k.K s.positiveTest).val t := by
  rw [mean_apply,mean_apply]
  have F := mean_int ((1.3:ℝ≥0) • k.K) s.positiveTest t
  refine (integral_mono (mean_int _ _ _) (F.mono_measure k.dom) (fun _ ↦ le_max_left _ _)).trans ?_
  have h := integral_mono_measure k.dom
    (ae_of_all _ fun _ ↦ show (0:ℝ) ≤ s.positiveTest.val _ from le_max_right _ _) F
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at h
  norm_num at h ⊢
  exact h

theorem positive (w : Corners s) (la : 0.6219 ≤ s.A) (l : -0.0048 ≤ s.β) (h : s.β ≤ 0.0089)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) (21/20)) :
    (mean k.H s.sourceTest).val t + s.β * (mean k.K w.Y).val t ≤ (mean k.K w.W).val t := by
  rw [← le_sub_iff_add_le]
  refine (k.comparison s t).trans ?_
  rw [mean_apply,mean_apply,mean_apply,← integral_const_mul,← integral_const_mul,
    ← integral_sub (mean_int _ _ _) ((mean_int _ _ _).const_mul _)]
  apply integral_mono_ae ((mean_int _ _ _).const_mul _)
    ((mean_int _ _ _).sub ((mean_int _ _ _).const_mul _))
  filter_upwards [k.band] with z hz
  exact w.bound la l h _ ⟨by linarith only [ht.1,hz.2],by linarith only [ht.2,hz.1]⟩

def smooth (w : Corners s) (la : 0.6219 ≤ s.A) (l : -0.0048 ≤ s.β) (h : s.β ≤ 0.0089) :
    Smoothed s where
  W := mean k.K w.W
  L := mean k.H s.sourceTest
  Y := mean k.K w.Y
  even := k.even _ w.even
  zero := k.zero w
  off := k.off w
  pos := k.positive w la l h

end Tilt
end Ruler170.Borel
#print axioms Ruler170.Borel.Tilt.positive
