module

public import Ruler170.ShareSymmetry

/-!
# The two quadratic charges at each excess point

The second charge is identically zero below 0.2. The same
component norm enters both terms.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

namespace Profiles
variable {k : Tilt} (p : Profiles k) (s : Setting)

theorem support_left (i : Fin 2) (x : ℝ) (a : s.components p.T i x ≠ 0) : 0.105103 ≤ x := by
  have b : 0.160103 ≤ s.b := s.sol.1.start.1
  have L : x ∈ interval s p.width := by_contra (fun e ↦ a (p.confined_to s i e))
  linarith only [L.1,p.cap,b]

theorem one_charge (h : p.Even) (i : Fin 2) {t : ℝ} (a : t ≤ 1) :
    -(charge t * Spectral.weight (s.components p.T i)) ≤
      dot (s.components p.T i) (p.high s (mirrorAt t (residual s)) i) := by
  apply averaged (t := t) (prod (s.valid _ i) (p.high_valid s _ i)) (s.regular p.T i).second
  intro x
  rw [p.reflected_dot s h i t x,p.reflected_dot s h i t (t-x)]
  exact reflected_cost a _ (p.support_left s i) x

theorem reflected_lag (h : p.Even) {t : ℝ} (a : t ≤ 1) :
    -(charge t * power (s.components p.T)) ≤ (right s.R (mean k.H s.sourceTest)).val t := by
  rw [p.reflected_pair,power,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ ↦ p.one_charge s h i a

theorem both_lags (h : p.Even) (d : Localization.Data s.a s.b s.μ) (w : Corners s)
    {t : ℝ} (a : t ∈ Icc s.b 1) :
    -(Smoothed.fee t * power (s.components p.T)) ≤ (both s.R (s.tests d k w).L).val t := by
  change -((0.726+charge t) * power (s.components p.T)) ≤
    (slice s.R (s.tests d k w).L).val t + (right s.R (mean k.H s.sourceTest)).val t
  rw [add_mul,neg_add]
  exact add_le_add (p.later_lag s d w a.1) (p.reflected_lag s h a.2)

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.both_lags
