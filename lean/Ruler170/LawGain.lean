module

public import Ruler170.LawContact

/-! Pago del salto con una diferencia de valores del núcleo y dos momentos. -/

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

theorem coupled_int {κ f : ℝ → ℝ} (a : Good κ) (s : Signal f) :
    Integrable (fun z : ℝ × ℝ ↦ f z.1 * f z.2 * (κ (z.1-z.2)-κ (z.1+z.2)))
      (volume.prod volume) := by
  obtain ⟨C,c⟩ := a.bdd
  have E : Integrable (fun z : ℝ × ℝ ↦ f z.1 * f z.2 * κ (z.1+z.2)) (volume.prod volume) :=
    (s.first.mul_prod s.first).mul_bdd (c := C)
      (a.meas.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (c _))
  simp_rw [mul_sub]
  exact (double_int a s).sub E

def gain {k : Tilt} (p : Profiles k) (u : Front) :=
  Shares.power (products p.N (impulse u).val)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem gain_le {k : Tilt} (p : Profiles k) {κ : ℝ → ℝ} (a : Density k κ)
    {C E : ℝ} (b : Contact κ C E) (n : 0 ≤ E) :
    gain p u ≤ C*u.V^2 + E*u.V*√(2*u.V) := by
  have s := impulse_signal d
  have M : Integrable (mag u) := s.first.abs
  have R : Integrable (arm u) := weighted_int d
  have L := coupled_int a.regular.good s
  have A₁ := (R.mul_prod R).const_mul (2*C)
  have A₂ : Integrable (fun z : ℝ × ℝ ↦ arm u z.1*mag u z.2 + mag u z.1*arm u z.2)
      (volume.prod volume) := (R.mul_prod M).add (M.mul_prod R)
  have t : 2*gain p u ≤ ∫ z : ℝ × ℝ,
      2*C*(arm u z.1*arm u z.2)+E*(arm u z.1*mag u z.2 + mag u z.1*arm u z.2)
        ∂(volume.prod volume) := by
    rw [gain,density_energy p a s,reflect_energy a.regular.good s (impulse_odd d)]
    refine (integral_prod (fun z : ℝ × ℝ ↦ (impulse u).val z.1 * (impulse u).val z.2 *
      (κ (z.1-z.2)-κ (z.1+z.2))) L).symm.trans_le ?_
    exact integral_mono L (A₁.add (A₂.const_mul E)) (fun z ↦ point d a.even b _ _)
  rw [integral_add A₁ (A₂.const_mul E),integral_const_mul,integral_const_mul,
    integral_add (R.mul_prod M) (M.mul_prod R),integral_prod_mul (arm u) (arm u),
    integral_prod_mul (arm u) (mag u),integral_prod_mul (mag u) (arm u),
    show (∫ x, arm u x) = u.V from impulse_first d] at t
  have v : (∫ x, mag u x) ≤ √(2*u.V) := impulse_integral d
  linarith only [t,mul_le_mul_of_nonneg_left v (mul_nonneg n (Gap.law_pos d))]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.coupled_int
#check @Law.gain_le
#print axioms Law.coupled_int
#print axioms Law.gain_le
