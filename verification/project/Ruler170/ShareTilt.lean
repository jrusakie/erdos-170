module

public import Ruler170.ShareIntegrals

/-!
# Moving exponential factors between the two profiles

For a compactly supported signed profile N, use its exponential
tilts of orders 2 and 4. In the product of two profiles the
exponent 4 on the first variable is 2 on both variables plus
2 on their difference.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open MeasureTheory.Measure

def confined (δ : ℝ) (μ : Measure ℝ) := ∀ᵐ z ∂μ, z ∈ Icc (-δ) δ

def tuned (a : ℝ) (μ : Measure ℝ) :=
  μ.withDensity fun x ↦ ENNReal.ofReal (exp (a*x))

variable {δ : ℝ} {μ ν : Measure ℝ}

theorem finite_tuned [IsFiniteMeasure μ] (a : ℝ) (h : confined δ μ) :
    IsFiniteMeasure (tuned a μ) := by
  have E : IntegrableOn (fun x ↦ exp (a*x)) (Icc (-δ) δ) μ :=
    (continuous_const.mul continuous_id).rexp.integrableOn_Icc
  rw [IntegrableOn,restrict_eq_self_of_ae_mem h] at E
  exact isFiniteMeasure_withDensity_ofReal E.hasFiniteIntegral

theorem tuned_apply (a : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂tuned a μ) = ∫ x, exp (a*x) * f x ∂μ := by
  have E : Measurable (fun x : ℝ ↦ exp (a*x)) := by fun_prop
  rw [tuned,integral_withDensity_eq_integral_toReal_smul₀ E.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

def enclosed (δ : ℝ) (m : Factor) := confined δ m.pos ∧ confined δ m.neg

def phased (a : ℝ) (m : Factor) (h : enclosed δ m) : Factor :=
  ⟨tuned a m.pos,tuned a m.neg,finite_tuned a h.1,finite_tuned a h.2⟩

theorem two_tilts (μ ν : Measure ℝ) (g : ℝ → ℝ) :
    against (tuned 4 μ) ν (fun x ↦ exp (-2*x)*g x) =
    against (tuned 2 μ) (tuned 2 ν) g := by
  simp only [against,tuned_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with b
  rw [← mul_assoc,← exp_add,← mul_assoc,← exp_add]
  congr 2
  ring

theorem cross_tilt (m : Factor) (h : enclosed δ m) (g : ℝ → ℝ) :
    cross (phased 4 m h) m (fun x ↦ exp (-2*x)*g x) = (phased 2 m h).pairing g := by
  simp only [cross,phased,Factor.pairing,two_tilts]

structure Profiles (k : Tilt) where
  width : ℝ
  nonneg : 0 ≤ width
  cap : width ≤ 0.055
  N : Factors
  fits : ∀ i, enclosed width (N i)
  plain : ∀ g, Good g → (∫ x, g x ∂k.K) = ∑ i, (N i).pairing g
  mixed : ∀ g, Good g ∨ Continuous g →
    (∫ x, g x ∂k.H) = ∑ i, cross (phased 4 (N i) (fits i)) (N i) g

namespace Profiles
variable {k : Tilt} (p : Profiles k)

def T : Factors := fun i ↦ phased 2 (p.N i) (p.fits i)
def P : Factors := fun i ↦ phased 4 (p.N i) (p.fits i)

theorem match_H : Matches p.T k.H := by
  intro g h
  rw [p.mixed _ (Or.inr (by fun_prop))]
  exact Finset.sum_congr rfl fun i _ ↦ cross_tilt _ (p.fits i) _

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.match_H
