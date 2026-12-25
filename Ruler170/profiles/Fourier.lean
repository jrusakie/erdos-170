module

public import Profiles.NoSigns

/-!
# The probability normalization and all choices of real Fourier signs

The positive remainder is represented by its angle law, an arbitrary
probability on ℝ. The alleged root need only supply three real numbers.
Even the three real-part equalities already fail.
-/
@[expose] public section
open Real MeasureTheory
open scoped NNReal
namespace Ruler170.Example

noncomputable def M : ℝ := 10001341/6400000
noncomputable def Z : ℝ := Real.sqrt (M^2-2)
noncomputable def β : ℝ := Z/M
noncomputable def sineMode (t : ℝ) := ∫ x, sin (t*x) ∂(law : Measure ℝ)
noncomputable def residualMode (t : ℝ) :=
  (mode t^2 + sineMode t^2 - 2*sinc t)/Z^2

def Split (θ : ℝ) (η : Measure ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    mode (k*θ)/M = (1-β)*(∫ x, cos (k*x) ∂η) + β*r k ∧
    (r k)^2 = residualMode (k*θ)

theorem no_split {θ : ℝ} (hθ : BestAngle θ) (η : Measure ℝ) [IsProbabilityMeasure η]
    (r : ℕ → ℝ) : ¬ Split θ η r := by
  intro he
  have hm : 0 < M := by norm_num [M]
  have hz : 0 < Z := Real.sqrt_pos.mpr (by norm_num [M])
  have hw : Z < M := (Real.sqrt_lt (by norm_num [M]) hm.le).mpr (by linarith)
  let c : ℝ≥0 := ⟨M-Z,sub_nonneg.mpr hw.le⟩
  let ξ := c • η
  have hc : (c:ℝ) = M-Z := rfl
  have ht : ξ.real Set.univ = remainderMass := by
    unfold ξ
    rw [measureReal_nnreal_smul_apply,probReal_univ,mul_one,hc]
    rfl
  have one (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 3) :
      mode (k*θ)^2 - 2*sinc (k*θ) ≤
        (mode (k*θ) - ∫ x, cos (k*x) ∂ξ)^2 := by
    obtain ⟨h,h'⟩ := he k hl hu
    unfold β at h
    unfold residualMode at h'
    rw [eq_div_iff (pow_ne_zero _ hz.ne')] at h'
    have hh : mode (k*θ)-(M-Z)*(∫ x, cos (k*x) ∂η) = r k*Z := by
      field_simp at h
      linarith only [h]
    unfold ξ
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,hc,hh,mul_pow,h']
    linarith only [sq_nonneg (sineMode (k*θ))]
  apply no_three_modes ξ cos hθ ht continuous_cos.measurable abs_cos_le_one
  · simpa only [Nat.cast_one,one_mul] using one 1 (by decide) (by decide)
  · simpa only [T₂_cos,Nat.cast_ofNat] using one 2 (by decide) (by decide)
  · simpa only [T₃_cos,Nat.cast_ofNat] using one 3 (by decide) (by decide)

end Ruler170.Example
#print axioms Ruler170.Example.no_split
