module

public import Ruler170.SpillTariff
import all Ruler170.DriftTransport

/-! Recorte de la prueba de exceso usando la positividad de la parte conservada. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

/-- Sólo importa el signo después de promediar y dentro del soporte. -/
def Allowed (b : ℝ) (k : Tilt) (c : Test) : Prop :=
  ∀ x ∈ Icc b 1, 0 ≤ (mean k.K c).val x

theorem allowed {b : ℝ} {k : Tilt} {c : Test} (h : ∀ x, 0 ≤ c.val x) :
    Allowed b k c := by
  intro x _
  rw [mean_apply]
  exact integral_nonneg fun z ↦ h (x-z)

variable {s : Setting} {k : Tilt} {c : Test}

theorem cut (hc : Allowed s.b k c) :
    -read (mean k.K c) (s.H+s.β • s.P) ≤ read (mean k.K c) s.R := by
  have e : 0 ≤ read (mean k.K c) s.U := by
    rw [Setting.U,(read _).map_smul,smul_eq_mul,evaluate]
    refine mul_nonneg (div_nonneg zero_le_one s.small.le) (integral_nonneg_of_ae ?_)
    have a : ∀ᵐ r ∂Dual.clipped s.μ s.b, r ∈ Icc s.b 1 :=
      ae_mono (Dual.clipping s.μ s.b).2 (ae_restrict_mem measurableSet_Icc)
    exact a.mono hc
  rw [s.deviation,_root_.map_sub (read _) s.U (s.H+s.β • s.P)]
  linarith only [e]

theorem cut_pair (p : Profiles k) (f g : Test) (hc : Allowed s.b k c) :
    pairing (s.components p.T) (p.contour s (f-c) g) - read (mean k.K c) (s.H+s.β • s.P) ≤
      pairing (s.components p.T) (p.contour s f g) := by
  rw [p.expansion,p.expansion,Means.sub,read_sub]
  linarith only [cut (s := s) hc]

def floorAt (u : Front) (k : Tilt) (t a : ℝ) (c : Test) :=
  u.after k t - u.γ * (ceiling (u.loss k) (Ioo (t-u.b) t) +
    ceiling (u.U k) (Ioo (t-u.b) t)) - a - read (mean k.K c) u.ref

def curve (u : Front) (p : Profiles k) (t : ℝ) (c : Test) : Signals :=
  contours p u.b (u.third t - c) (u.fourth t)

theorem local_estimate {C : ℝ} (g : Marked C s.μ) (d : LocalBounds s.a s.b s.μ)
    (w : Corners s) (p : Profiles k) (h : p.Even) {t a : ℝ}
    (ha : Interaction (front s w) k t a) (hc : Allowed s.b k c) :
    floorAt (front s w) k t a c + pairing (s.components p.T) (curve (front s w) p t c) ≤
      (s.tests_core_five d k w).excessTest.val t + tariff t * Shares.power (s.components p.T) := by
  let u := s.tests_core_five d k w
  have A : -(s.γ * mixedLoss w k t) ≤ (right s.G u.g).val t - (right s.G u.W).val t :=
    mixed_mass_core_five w k t d
  have B : -a ≤ (slice s.E u.g).val t - 1/2*(right s.E u.W).val t := interaction g d w ha
  have D : pairing (s.components p.T) (p.contour s (excessLeft w t) (excessRight t s)) =
      termsExcess t u := p.excess_linear_core_five w d t
  have E := cut_pair (s := s) p (excessLeft w t) (excessRight t s) hc
  rw [D] at E
  change Shares.first s u.W u.Y t - s.γ*mixedLoss w k t - a -
    read (mean k.K c) (s.H+s.β • s.P) +
    pairing (s.components p.T) (p.contour s (excessLeft w t - c) (excessRight t s)) ≤
    u.excessTest.val t + _
  rw [split_excess]
  unfold u at *
  linarith only [A,B,E,lag p s h d w t]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @allowed
#check @cut_pair
#check @local_estimate
#print axioms allowed
#print axioms cut_pair
#print axioms local_estimate
