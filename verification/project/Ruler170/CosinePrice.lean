module

public import Ruler170.SineRatio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A supporting quadratic for the cosine on the entire real line -/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Spectral
open Harmonic

private def g (s t : ℝ) := 2*s*cos t + sin s*t^2

private theorem tangent {s : ℝ} (l : 0 ≤ s) (h : s ≤ π/2) (t : ℝ) (u : 0 ≤ t) :
    g s s ≤ g s t := by
  let D := fun x ↦ 2*(x*sin s-s*sin x)
  have d (r : ℝ) : HasDerivAt (g s) (D r) r := by
    unfold g D
    convert (((hasDerivAt_cos r).const_mul (2*s)).add
      (((hasDerivAt_id' r).pow 2).const_mul (sin s))) using 1
    ring
  have b : s ≤ π := h.trans (half_le_self pi_pos.le)
  rcases le_total t s with p|p
  · have H : AntitoneOn (g s) (Icc 0 s) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc ..)
        (fun r _ ↦ (d r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (d r).hasDerivWithinAt) ?_
      intro r hr
      have m : r ∈ Icc 0 s := interior_subset hr
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (chord m.1 m.2 b))
    exact H ⟨u,p⟩ ⟨l,le_rfl⟩ p
  have H : MonotoneOn (g s) (Ici s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici _)
      (fun r _ ↦ (d r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (d r).hasDerivWithinAt) ?_
    intro r hr
    have m : s ≤ r := interior_subset hr
    apply mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    apply sub_nonneg.mpr
    rcases le_total r π with k|k
    · exact chord l m k
    have E := chord l h (half_le_self pi_pos.le)
    rw [sin_pi_div_two,mul_one] at E
    have T := mul_le_mul_of_nonneg_right k (sin_nonneg_of_nonneg_of_le_pi l b)
    linarith only [l,E,T,mul_le_mul_of_nonneg_left (sin_le_one r) l]
  exact H self_mem_Ici p p

theorem cosine_quadratic {s : ℝ} (l : 0 ≤ s) (h : s ≤ π/2) :
    ∃ c : ℝ, ∀ t : ℝ, cos s - c*(t^2 - s^2) ≤ cos t := by
  rcases l.eq_or_lt with e|p
  · rw [← e]
    refine ⟨1/2,fun t ↦ ?_⟩
    rw [cos_zero]
    linarith only [one_sub_sq_div_two_le_cos (x := t)]
  refine ⟨sin s/(2*s),fun t ↦ ?_⟩
  have H := tangent p.le h |t| (abs_nonneg t)
  unfold g at H
  rw [cos_abs,sq_abs] at H
  field_simp
  linarith only [H]

end Ruler170.Spectral
#print axioms Ruler170.Spectral.cosine_quadratic
