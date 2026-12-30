module

public import Ruler170.LawRamp

/-! Dos lecturas escalares de la densidad del núcleo para los escalones y las rampas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


theorem energy_top {κ f : ℝ → ℝ} {M : ℝ} (m : Good κ) (a : ∀ x, κ x ≤ M)
    (s : Signal f) (n : ∀ x, 0 ≤ f x) : energy κ f ≤ M * (∫ x, f x)^2 := by
  have E := double_int m s
  have I := (s.first.mul_prod s.first).mul_const M
  have U := integral_mono E I fun z ↦
    mul_le_mul_of_nonneg_left (a (z.1-z.2)) (mul_nonneg (n z.1) (n z.2))
  rw [integral_prod _ E,integral_prod _ I] at U
  simp only [integral_mul_const,integral_const_mul] at U
  unfold energy
  exact U.trans_eq (by ring)

def pulses {k : Tilt} (p : Profiles k) (u : Front) :=
  Shares.power (products p.N (bump u 0))

structure Limits {k : Tilt} (p : Profiles k) (u : Front) : Prop where
  jump : gain p u ≤ 0.000041
  slope : pulses p u ≤ 8.1e-9

/-- El rival y su ley no intervienen en el certificado. -/
def Kernel (k : Tilt) (v : ℝ) : Prop :=
  ∃ (κ : ℝ → ℝ) (C E M : ℝ), Density k κ ∧ Contact κ C E ∧ 0 ≤ E ∧
    (∀ x, κ x ≤ M) ∧ C*v^2 + E*v*√(2*v) ≤ 0.000041 ∧ M*v^2 ≤ 8.1e-9

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k)
include d

theorem pulses_le {κ : ℝ → ℝ} (h : Density k κ) {M : ℝ} (a : ∀ x, κ x ≤ M) :
    pulses p u ≤ M * u.V^2 := by
  rw [pulses,density_energy p h (bump_signal d)]
  have e := energy_top h.regular.good a (bump_signal d) (bump_nonneg u 0)
  rw [bump_area d] at e
  exact e

theorem limits_of_kernel (h : Kernel k u.V) : Limits p u := by
  obtain ⟨_,_,_,_,s,c,r,a,j,l⟩ := h
  exact ⟨(gain_le d p s c r).trans j,(pulses_le d p s a).trans l⟩

theorem pulse_site (e : p.Even) (c a h : ℝ) :
    Shares.power (site p u.b c a h (pulse d)) ≤ fee u.b c a h * pulses p u :=
  site_bound p u.b c a h (pulse d) (filtered_even p e (bump_signal d)
    (bump_even u) (bump_off d))

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.energy_top
#check @Law.pulses_le
#check @Law.limits_of_kernel
#check @Law.pulse_site
#print axioms Law.energy_top
#print axioms Law.pulses_le
#print axioms Law.limits_of_kernel
#print axioms Law.pulse_site
