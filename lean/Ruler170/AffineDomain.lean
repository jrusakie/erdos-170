module

public import Ruler170.AffineLaw

/-!
# A domain of initial laws and scalar parameters only

The endpoint reference, extensions and fixed directions are common
to all admissible data. The gap location and the tail distribution
are absent.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

structure Domain (B : Source) (u : Front) : Prop where
  stationary : ∃ w, Stationary.Solution u.a u.b u.h w
  variation : Stationary.Variation u.a u.b u.h u.p
  first : u.W = B.W
  second : u.Y = B.Y
  A : u.A ∈ Icc (0.621922:ℝ) 0.630288
  gap : u.γ ∈ Icc (0:ℝ) 0.004416
  total : u.A + u.γ ≤ 81/128
  shift : u.β = u.A + u.γ - u.a
  limits : u.β ∈ Icc (-0.004679:ℝ) 0.006212
  law : ∃ (η : Measure ℝ) (_ : IsFiniteMeasure η), η.real univ = 1 ∧
    (∀ᵐ x ∂η, x ∈ Ico (0:ℝ) (1/20)) ∧ Dual.correlation η = u.law
  even : u.law.map Neg.neg = u.law
  mass : u.law.real univ = 1
  support : ∀ᵐ z ∂u.law, z ∈ Ioo (-(1/20:ℝ)) (1/20)
  moment : (∫ t, t^2 ∂u.law) = 2*u.V

theorem domain {B : Source} (t : B.Ready) (s : Setting) (d : Localization.Data s.a s.b s.μ)
    (l : 0.62660077360 ≤ s.a) : Domain B (front s (Source.corners t s)) := by
  refine ⟨⟨s.w,s.sol⟩,s.slope,rfl,rfl,⟨d.low,d.high⟩,⟨d.gap_lo,d.gap_hi⟩,?_,rfl,?_,
    ⟨probability s.μ,inferInstance,normalized s.small,confined,normalized_law s.small⟩,
    Dual.kernel_even _,Dual.kernel_mass s.small,Dual.kernel_support _,Dual.kernel_moment s.small⟩
  · exact d.total.trans (by norm_num)
  change -0.004679 ≤ s.β ∧ s.β ≤ 0.006212
  exact ⟨by unfold Setting.β Split.shift; linarith only [d.diff_lo,d.gap_lo],
    (abs_le.mp (s.shift_cap d l)).2⟩

end Ruler170.Affine
#print axioms Ruler170.Affine.domain
