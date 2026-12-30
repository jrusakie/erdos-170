module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Comparing losses at two frequencies

Use the derivative of the Wronskian on the first half-period. Past it,
the chord from zero to the reference angle covers the whole tail.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Harmonic

private def bracket (q x : ℝ) := q*cos (q*x)*sin x - sin (q*x)*cos x

private theorem bracket_nonneg {q : ℝ} (p : 0 ≤ q) (e : q ≤ 1) :
    ∀ x ∈ Icc 0 π, 0 ≤ bracket q x := by
  let D := fun x ↦ (1-q^2)*sin (q*x)*sin x
  have H (x : ℝ) : HasDerivAt (bracket q) (D x) x := by
    have d : HasDerivAt (fun y : ℝ ↦ q*y) (q*1) x := (hasDerivAt_id' x).const_mul q
    unfold bracket D
    convert (((d.cos.const_mul q).mul (hasDerivAt_sin x)).sub
      (d.sin.mul (hasDerivAt_cos x))) using 1
    ring
  have M : MonotoneOn (bracket q) (Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc ..)
      (fun x _ ↦ (H x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (H x).hasDerivWithinAt) ?_
    intro x h
    obtain ⟨l,u⟩ := interior_subset h
    have i := sin_nonneg_of_nonneg_of_le_pi l u
    have j := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg p l) ((mul_le_of_le_one_left l e).trans u)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (by nlinarith only [p,e])) j) i
  intro x hx
  simpa [bracket] using M (left_mem_Icc.mpr pi_pos.le) hx hx.1

theorem compare_sine {q x y : ℝ} (p : 0 ≤ q) (e : q ≤ 1)
    (a : 0 < x) (b : x ≤ y) (c : y < π) :
    sin (q*x) / sin x ≤ sin (q*y) / sin y := by
  have pos (u : ℝ) (hu : u ∈ Icc x y) : 0 < sin u :=
    sin_pos_of_pos_of_lt_pi (a.trans_le hu.1) (hu.2.trans_lt c)
  let f := fun u ↦ sin (q*u)/sin u
  let D := fun u ↦ bracket q u / (sin u)^2
  have H (u : ℝ) (hu : u ∈ Icc x y) : HasDerivAt f (D u) u := by
    have d : HasDerivAt (fun y : ℝ ↦ q*y) (q*1) u := (hasDerivAt_id' u).const_mul q
    unfold f D bracket
    convert d.sin.div (hasDerivAt_sin u) (pos u hu).ne' using 1
    ring
  have M : MonotoneOn f (Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc ..)
      (fun u hu ↦ (H u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (H u (interior_subset hu)).hasDerivWithinAt) ?_
    intro u hu
    obtain ⟨l,h⟩ := interior_subset hu
    exact div_nonneg (bracket_nonneg p e u ⟨a.le.trans l,h.trans c.le⟩) (sq_nonneg _)
  exact M (left_mem_Icc.mpr b) (right_mem_Icc.mpr b) b

theorem chord {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ π) :
    x * sin y ≤ y * sin x := by
  rcases (a.trans b).eq_or_lt with h|p
  · have u : x = 0 := by linarith
    simp [u,← h]
  have z : x/y ≤ 1 := (div_le_one p).mpr b
  have q : x/y * sin y ≤ sin x := by
    simpa [div_mul_cancel₀ _ p.ne'] using
      strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩ ⟨p.le,c⟩
        (sub_nonneg.mpr z) (div_nonneg a p.le) (sub_add_cancel _ _)
  rw [div_mul_eq_mul_div,div_le_iff₀ p,mul_comm (sin x)] at q
  exact q

theorem scaled_sine {x y q : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ π)
    (h : y ≤ π * sin y) (e : 1 ≤ q) : |sin (q*x)| ≤ q * sin x := by
  have m : x ≤ q*x := le_mul_of_one_le_left a e
  rcases le_or_gt (q*x) π with t|t
  · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (a.trans m) t)]
    rcases a.eq_or_lt with z|p
    · simp [← z]
    apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc,mul_comm x q]
    exact chord a m t
  have p := sin_nonneg_of_nonneg_of_le_pi (a.trans b) c
  have yp : 0 < y := by
    by_contra! h
    have z : x = 0 := by linarith
    rw [z,mul_zero] at t
    exact pi_pos.not_gt t
  refine (abs_sin_le_one _).trans (le_of_mul_le_mul_left ?_ yp)
  rw [mul_one]
  calc
    _ ≤ π * sin y := h
    _ ≤ q*x*sin y := mul_le_mul_of_nonneg_right t.le p
    _ = q*(x*sin y) := mul_assoc ..
    _ ≤ q*(y*sin x) := mul_le_mul_of_nonneg_left (chord a b c) (by linarith)
    _ = _ := by ring

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.compare_sine
#print axioms Ruler170.Harmonic.scaled_sine
