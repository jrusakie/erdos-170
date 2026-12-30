module

public import Ruler170.ExcessTest
public import Ruler170.Joint

/-!
# From pointwise tests to the two integral estimates

The allowance for the linear terms is expressed by the square root of the
largest admissible square. All integrations, including empty parts, are
consequences. No measurable choice of pointwise witnesses is needed.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Smoothed
open Ruler170.Dual Reduction
variable {s : Setting} (u : Smoothed s)

def allow (P Q : ℝ) := Real.sqrt (4*P*Q)
def fixedPrice : ℝ := (1.08*(4.5+3.6))^2

def GapTest (q C P : ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) s.b, Translation.Enclosure C t
    (u.gapTest.val t + q + allow P (Translation.price t))

def ExcessTest (q P : ℝ) : Prop :=
  ∀ t ∈ Icc s.b 1, 0.058 ≤ u.excessTest.val t + fee t*q + allow P fixedPrice

theorem floor {P Q e : ℝ} (h : e^2 ≤ 4*P*Q) : -allow P Q ≤ e :=
  neg_le.mpr (Real.le_sqrt_of_sq_le (by rw [neg_sq]; exact h))

theorem gap_payment (d : Localization.Data s.a s.b s.μ)
    {q C P : ℝ} (hp : 0 ≤ P) (hc : 0 ≤ C) (h : u.GapTest q C P) :
    Translation.GapData ((cross s.μ).restrict (Ioo 0 s.b)) s.A (variance s.μ) C
      P (u.G+s.γ*q) := by
  let ν := (cross s.μ).restrict (Ioo 0 s.b)
  let n := fun t ↦ u.gapTest.val t + q + allow P (Translation.price t)
  let l := fun t ↦ -allow P (Translation.price t)
  have e : (fun t ↦ n t + l t) = fun t ↦ u.gapTest.val t + q := by
    funext t
    unfold n l
    ring
  have i := (good u.gapTest).integrable ν
  refine ⟨hp,hc,?_,n,l,?_,?_,?_⟩
  · have hb := s.sol.1.start.1
    have hsub : Ioo (0:ℝ) 0.02 ⊆ Ioo 0 s.b := Ioo_subset_Ioo le_rfl (by linarith)
    rw [measureReal_restrict_apply measurableSet_Ioo,inter_eq_left.mpr hsub]
    exact d.small
  · rw [e]
    exact i.add (integrable_const q)
  · have m : ν.real univ = s.A*s.γ := by
      unfold ν
      rw [Setting.A,Setting.γ,gap_eq,mul_div_cancel₀ _ s.small.ne',measureReal_restrict_apply_univ]
    change (∫ t, n t+l t ∂ν) ≤ _
    rw [e,integral_add i (integrable_const q),integral_const,smul_eq_mul,m,
      show (∫ t, u.gapTest.val t ∂ν) = _ from u.gap_integral]
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine ⟨h t ht,?_⟩
    unfold l
    rw [neg_sq,allow,Real.sq_sqrt (mul_nonneg (by positivity) (Translation.nonneg t))]

theorem excess_payment (d : Localization.Data s.a s.b s.μ)
    {q P : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ P) (h : u.ExcessTest q P) :
    Translation.ExcessData (overflow s.μ s.b) s.A P (u.E+0.00107*q) := by
  let ν := overflow s.μ s.b
  let n := fun t ↦ u.excessTest.val t + fee t*q + allow P fixedPrice
  let l := fun _ : ℝ ↦ -allow P fixedPrice
  have e : (fun t ↦ n t + l t) = fun t ↦ u.excessTest.val t + fee t*q := by
    funext t
    unfold n l
    ring
  have i := (good u.excessTest).integrable ν
  have j := (fee_int ν).mul_const q
  refine ⟨hp,d.excess,n,l,?_,?_,?_⟩
  · rw [e]
    exact i.add j
  · have cost := fee_bound (ν := ν) s.a_pos d.excess d.later
    rw [e,integral_add i j,integral_mul_const,u.excess_integral]
    linarith only [mul_le_mul_of_nonneg_right cost hq]
  · have full : ∀ᵐ t ∂ν, t ∈ Icc s.b 1 :=
      ae_mono (show overflow s.μ s.b ≤ (cross s.μ).restrict (Icc s.b 1) from Measure.sub_le)
        (ae_restrict_mem measurableSet_Icc)
    filter_upwards [full] with t ht
    refine ⟨h t ht,?_⟩
    unfold l
    rw [neg_sq,allow,Real.sq_sqrt (mul_nonneg (by positivity)
      (show 0 ≤ fixedPrice from sq_nonneg _))]
    exact le_rfl

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.gap_payment
#print axioms Ruler170.Borel.Smoothed.excess_payment
