module

public import Ruler170.ShareNumbers
public import Ruler170.ShareJumps

/-!
# Bound for the directed part of the quadratic term

Use the distribution already attached to the components. No new
comparison to a separate spectral measure is needed.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

namespace Profiles
variable {k : Tilt} (p : Profiles k) (s : Setting)
    (d : Localization.Data s.a s.b s.μ) (w : Corners s)

theorem lag {t c : ℝ} (a : exp (-2*t) ≤ c) :
    -(c * power (s.components p.T)) ≤ (slice s.R (s.tests d k w).L).val t := by
  let σ := distribution (s.components p.T)
  have f : IsFiniteMeasure σ := finite_distribution (s.regular p.T)
  have E : (s.tests d k w).Wave σ := s.lag_wave p.match_H _ rfl
  have C : σ.real univ = power (s.components p.T) :=
    (canonical (s.regular p.T) fun i ↦ (s.valid p.T i).good).sum.symm
  rw [← left_read,E,damp]
  have F : |exp (-2*t) * wave σ t| ≤ c * power (s.components p.T) := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul a ((wave_bound σ t).trans_eq C) (abs_nonneg _)
      ((exp_pos _).le.trans a)
  exact (abs_le.mp F).1

theorem positive_lag {t : ℝ} (e : 0 ≤ t) :
    -power (s.components p.T) ≤ (slice s.R (s.tests d k w).L).val t := by
  have h : exp (-2*t) ≤ 1 := exp_le_one_iff.mpr (by linarith only [e])
  simpa only [one_mul] using p.lag s d w h

theorem later_lag {t : ℝ} (e : s.b ≤ t) :
    -(0.726 * power (s.components p.T)) ≤ (slice s.R (s.tests d k w).L).val t :=
  p.lag s d w (directed (s.sol.1.start.1.trans e))

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.later_lag
