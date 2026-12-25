module

public import Profiles.All
public import Profiles.Sine
import all Profiles.NoSigns

/-!
# The principal square root fails even with arbitrary phases of the original law

Use unnormalized masses. At frequency r, powerAt r fixes the squared modulus
of the transform of any alternative law with the same autocorrelation.
Only its real part would be specified by the real square root and the
positive remainder. We allow all three phases to vary independently.
-/
@[expose] public section
open Real MeasureTheory
open scoped NNReal
namespace Ruler170.Example

def possible (r x : ℝ) : Prop :=
  (x + √(powerAt r - 2*sinc r))^2 ≤ powerAt r

private theorem large_root {r b : ℝ}
    (h : b^2 < mode r^2 - 2*sinc r) :
    b < √(powerAt r - 2*sinc r) ∧
    (√(powerAt r - 2*sinc r))^2 = powerAt r - 2*sinc r := by
  have he : b^2 < powerAt r - 2*sinc r := by
    unfold powerAt
    linarith only [h,sq_nonneg (sineMode r)]
  exact ⟨Real.lt_sqrt_of_sq_lt he,Real.sq_sqrt ((sq_nonneg _).trans he.le)⟩

private theorem later_mode {r b c x : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : b^2 < mode r^2 - 2*sinc r) (hs : 2*sinc r < 2*b*c)
    (hx : possible r x) : x < c := by
  obtain ⟨hl,he⟩ := large_root h
  by_contra! hge
  have hp := mul_le_mul hl.le hge hc.le (hb.trans hl).le
  unfold possible at hx
  nlinarith only [hp,he,hx,hs,sq_nonneg x]

theorem necessary_phases {θ x y z : ℝ} (h : BestAngle θ)
    (h1 : possible θ x) (h2 : possible (2*θ) y) (h3 : possible (3*θ) z) :
    x < -629/1000 ∧ y < 80/1000 ∧ z < 128/1000 := by
  obtain ⟨a,b,c⟩ := barriers h
  have hd := (large_root a).1
  unfold possible at h1
  have he := h1.trans_lt (first_small h)
  refine ⟨?_,later_mode (by norm_num) (by norm_num) b ?_ h2,
    later_mode (by norm_num) (by norm_num) c ?_ h3⟩
  · have hh := sq_lt_sq.mp he
    rw [abs_of_pos (by norm_num : (0:ℝ) < 30/1000)] at hh
    linarith only [hd,(abs_lt.mp hh).2]
  · linarith only [sinc_two h]
  · linarith only [sinc_three h]

/-- No positive remainder, even allowing independent phases at all three modes. -/
theorem no_phases {θ : ℝ} (h : BestAngle θ) {G : Type*} [MeasurableSpace G]
    (ξ : Measure G) [IsFiniteMeasure ξ] (f : G → ℝ)
    (hm : ξ.real Set.univ = remainderMass) (hf : Measurable f) (hr : ∀ a, |f a| ≤ 1)
    (h1 : possible θ (∫ a, f a ∂ξ))
    (h2 : possible (2*θ) (∫ a, T₂ (f a) ∂ξ))
    (h3 : possible (3*θ) (∫ a, T₃ (f a) ∂ξ)) : False := by
  obtain ⟨_,_,_,_,hp⟩ := tests ξ f hf hr
  obtain ⟨a,b,c⟩ := necessary_phases h h1 h2 h3
  linarith only [hp,a,b,c,hm.trans_lt mass_small]

theorem no_principal {θ : ℝ} (h : BestAngle θ)
    (η : Measure ℝ) [IsProbabilityMeasure η] :
    ¬ ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      possible (k*θ) (remainderMass * ∫ x, cos (k*x) ∂η) := by
  intro hall
  have hp : 0 < M := by norm_num [M]
  have hw : Z < M := (Real.sqrt_lt (by norm_num [M]) hp.le).mpr (by linarith)
  let c : ℝ≥0 := ⟨remainderMass,sub_nonneg.mpr hw.le⟩
  let ξ := c • η
  have hc : (c:ℝ) = remainderMass := rfl
  have ht : ξ.real Set.univ = remainderMass := by
    unfold ξ
    rw [measureReal_nnreal_smul_apply,probReal_univ,mul_one,hc]
  have one (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 3) :
      possible (k*θ) (∫ x, cos (k*x) ∂ξ) := by
    unfold ξ
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,hc]
    exact hall k hl hu
  apply no_phases h ξ cos ht continuous_cos.measurable abs_cos_le_one
  · simpa only [Nat.cast_one,one_mul] using one 1 (by decide) (by decide)
  · simpa only [T₂_cos,Nat.cast_ofNat] using one 2 (by decide) (by decide)
  · simpa only [T₃_cos,Nat.cast_ofNat] using one 3 (by decide) (by decide)

end Ruler170.Example
#print axioms Ruler170.Example.no_phases
#print axioms Ruler170.Example.no_principal
#print axioms Erdos170.erdos170
#print axioms Erdos170.direct_formula
