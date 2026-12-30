module

public import Ruler170.ShareExpansion

/-!
# Recovering both inequalities before the dual norm estimate

Only the signs, the clipping limits and the original mass bounds
are used here. In particular there is no assumption bounding the
full integrand involving the unknown residual.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

namespace Profiles
variable {s : Setting} {k : Tilt} (p : Profiles k) (w : Corners s)
    (d : Localization.Data s.a s.b s.μ) (t : ℝ)

theorem gap_linear (l : 0.62660077360 ≤ s.a) :
    pairing (s.components p.T) ((p.gapFamily w).contour t) - frontCost k t w - backCost s k t ≤
      termsLeft t (s.tests d k w) + termsRight t (s.tests d k w) := by
  have E := add_le_add (jump_left k t w d) (jump_right k t s d l)
  rw [gap_left,gap_right _ _ _ (linear_int k s)] at E
  rw [gapFamily]
  change pairing _ (p.contour s (cutLeft t w) (cutRight s t)) - _ - _ ≤ _
  rw [p.expansion]
  exact le_trans (le_of_eq (by ring :
    _ = (read (mean k.K (cutLeft t w)) s.R - frontCost k t w) +
      (dot (mean k.H s.sourceTest).val (cutRight s t).val - backCost s k t))) E

theorem excess_linear :
    pairing (s.components p.T) ((p.excessFamily w).contour t) = termsExcess t (s.tests d k w) := by
  change pairing _ (p.contour s (excessLeft w t) (excessRight t s)) = _
  rw [p.expansion,excess_left,excess_right _ _ _ (linear_int k s)]
  rfl

theorem gap (l : 0.62660077360 ≤ s.a) (h : hill w) (a : t ∈ Ioo (0:ℝ) s.b) :
    (p.gapFamily w).bound t + pairing (s.components p.T) ((p.gapFamily w).contour t) ≤
      (s.tests d k w).gapTest.val t + power (s.components p.T) := by
  let u := s.tests d k w
  have e : (p.gapFamily w).bound t = psi s u.W u.Y t - frontCost k t w - backCost s k t -
      s.A * (mean (kernel s.μ) (lowerPhi s k)).val t - s.γ * gapLoss w k t := rfl
  have A : s.A * -(mean (kernel s.μ) (lowerPhi s k)).val t ≤
      s.A * (mean (kernel s.μ) (s.tests d k w).L).val t :=
    mul_le_mul_of_nonneg_left (lower_average s k t) s.a_pos.le
  rw [e,split_gap]
  unfold u
  linarith only [A,gap_mass w k t d h a,p.positive_lag s d w a.1.le,p.gap_linear w d t l]

theorem excess (h : p.Even) (a : t ∈ Icc s.b 1) :
    (p.excessFamily w).bound t + pairing (s.components p.T) ((p.excessFamily w).contour t) ≤
      (s.tests d k w).excessTest.val t + Smoothed.fee t * power (s.components p.T) := by
  let u := s.tests d k w
  have e : (p.excessFamily w).bound t = Shares.first s u.W u.Y t - s.γ * mixedLoss w k t -
      0.00059053/2 * globalLoss w k - 0.00024125 * p.lastLoss w := rfl
  have A : -(s.γ * mixedLoss w k t) ≤ (right s.G u.g).val t - (right s.G u.W).val t :=
    mixed_mass w k t d
  have B : (right s.E u.W).val t ≤ 0.00059053 * globalLoss w k := even_mass w k d a
  rw [e,p.excess_linear w d t,split_excess]
  unfold u at *
  linarith only [A,B,p.late_mass w d a,p.both_lags s h d w a]

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.gap
#print axioms Ruler170.Shares.Profiles.excess
