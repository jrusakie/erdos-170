module

public import Ruler170.WeightTight
public import Mathlib.MeasureTheory.Integral.Prod

/-! A coarse mass bound, obtained without any decimal approximation to the limit. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Weights
open Stationary
variable {a b : ℝ} {h : ℝ → ℝ} (p : Candidate a b h)
include p

theorem integral_phi : Integrable (phi h) ∧ (∫ t, phi h t) = (∫ x, h x)^2 := by
  let f (t x : ℝ) := h x * h (x+t)
  have m : Measurable (Function.uncurry f) :=
    (p.measurable.comp measurable_snd).mul
      (p.measurable.comp (measurable_snd.add measurable_fst))
  have C (x : ℝ) : (∫ t, f t x) = h x * ∫ t, h t := by
    unfold f
    rw [integral_const_mul,integral_add_left_eq_self]
  have F : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun x ↦ ?_),?_⟩
    · exact (p.integrable.comp_add_left x).const_mul (h x)
    change Integrable (fun x ↦ ∫ t, ‖f t x‖)
    have n (t x : ℝ) : ‖f t x‖ = f t x :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg (p.nonneg _) (p.nonneg _)))
    simp_rw [n,C]
    exact p.integrable.mul_const _
  refine ⟨F.integral_prod_left,?_⟩
  change (∫ t, ∫ x, f t x) = _
  rw [integral_integral_swap F]
  simp_rw [C]
  rw [integral_mul_const,sq]

theorem off_diagonal : 2 + a^2 ≤ (mass a h)^2 := by
  let g (t : ℝ) := a*h t + a*h (-t) + phi h t
  let w := (Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ))
  have I : Integrable w := (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator
    measurableSet_Icc
  have P := integral_phi p
  have J := p.integrable.const_mul a
  have K : Integrable (fun t ↦ a*h (-t)) := J.comp_neg
  have G : Integrable g := (J.add K).add P.1
  have W : (∫ t, w t) = 2 := by
    unfold w
    rw [integral_indicator measurableSet_Icc,setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1),smul_eq_mul]
    norm_num
  have M : (∫ t, w t) ≤ ∫ t, g t := by
    apply integral_mono I G
    intro t
    by_cases e : t ∈ Icc (-1:ℝ) 1
    · unfold w
      rw [indicator_of_mem e]
      exact p.profile.density_lower (Profile.window p.atom (axis_bounds p.start).1) e
    unfold w
    rw [indicator_of_notMem e]
    exact add_nonneg (add_nonneg (mul_nonneg p.atom_pos.le (p.nonneg _))
      (mul_nonneg p.atom_pos.le (p.nonneg _)))
      (integral_nonneg (fun _ ↦ mul_nonneg (p.nonneg _) (p.nonneg _)))
  unfold g at M
  have JK : Integrable (fun t ↦ a*h t + a*h (-t)) := J.add K
  rw [W,integral_add JK P.1,integral_add J K,P.2,integral_const_mul,
    integral_const_mul,integral_neg_eq_self h volume] at M
  rw [mass]
  linarith only [M]

theorem coarse : 3/2 < mass a h := by
  have A : 0.6 ≤ a := by linarith only [(abs_le.mp p.atom).1]
  have B : 0 < mass a h := add_pos_of_pos_of_nonneg p.atom_pos (integral_nonneg p.nonneg)
  by_contra! e
  linarith only [off_diagonal p,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.6) A 2,
    pow_le_pow_left₀ B.le e 2]

end Ruler170.Weights
#print axioms Ruler170.Weights.integral_phi
#print axioms Ruler170.Weights.off_diagonal
#print axioms Ruler170.Weights.coarse
