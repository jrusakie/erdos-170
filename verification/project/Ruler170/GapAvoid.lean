module

public import Ruler170.GapPositiveRow

/-! Monotonía fuera de un número finito de nudos y segunda diferencia simétrica. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

theorem increasing_avoiding {f : ℝ → ℝ} (hf : Continuous f) (knots : List ℝ)
    {a b : ℝ} (ab : a ≤ b)
    (test : ∀ x ∈ Ioo a b, x ∉ knots → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  induction knots generalizing a b with
  | nil =>
    have H : ∀ x ∈ interior (Icc a b), ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d := by
      rw [interior_Icc]
      exact fun x hx ↦ test x hx (by simp)
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf.continuousOn _ _
      (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
    · intro x hx
      obtain ⟨d,hd,_⟩ := H x hx
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,hd,hd'⟩ := H x hx
      rwa [hd.deriv]
  | cons c cs ih =>
    by_cases h : c ∈ Ioo a b
    · refine (ih h.1.le ?_).trans (ih h.2.le ?_)
      · intro x hx hn
        exact test x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hx.2.ne,hn])
      · intro x hx hn
        exact test x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',hn])
    apply ih ab
    intro x hx hn
    have ne : x ≠ c := fun e ↦ h (e ▸ hx)
    exact test x hx (by simp [ne,hn])

theorem symm_sum {f : ℝ → ℝ} (hf : Continuous f) (knots : List ℝ)
    {s z a c : ℝ}
    (test : ∀ v ∈ Ioo 0 |z|, v ∉ knots →
      ∃ d e : ℝ, HasDerivAt f d (s+v) ∧ HasDerivAt f e (s-v) ∧
        -(2*a*v) - c ≤ d-e) :
    2*f s - a*z^2 - c*|z| ≤ f (s+z)+f (s-z) := by
  let G := fun v : ℝ ↦ f (s+v) + f (s-v) + a*v^2 + c*v
  have H : G 0 ≤ G |z| := by
    apply increasing_avoiding (by unfold G; fun_prop) knots (abs_nonneg _)
    intro v hv hn
    obtain ⟨d,e,hd,he,w⟩ := test v hv hn
    have D := hd.comp v ((hasDerivAt_id' v).const_add s)
    have E := he.comp v ((hasDerivAt_id' v).const_sub s)
    exact ⟨_, ((D.add E).add (((hasDerivAt_id' v).pow 2).const_mul a)).add
      ((hasDerivAt_id' v).const_mul c), by norm_num; linarith only [w]⟩
  simp only [G,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sq_abs] at H
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at H ⊢
    linarith only [H]
  · rw [abs_of_nonpos h,← sub_eq_add_neg,sub_neg_eq_add] at H
    rw [abs_of_nonpos h]
    linarith only [H]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.increasing_avoiding
#check @Gap.symm_sum
#print axioms Gap.increasing_avoiding
#print axioms Gap.symm_sum
