module

public import Ruler170.ReserveQuartic

/-! Momentos de una suma de dos desplazamientos para medidas pares. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact


open Gap

def quart (a b x : ℝ) := a*x^2 + b*x^4
def mFour (μ : Measure ℝ) := ∫ z, z^4 ∂μ

theorem k_int (k : Tilt) {f : ℝ → ℝ} (g : Continuous f) : Integrable f k.K := by
  have E : IntegrableOn f (Icc (-0.11:ℝ) 0.11) k.K := g.integrableOn_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem k.band] at E

theorem quart_average {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    (j : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f μ)
    (e : (∫ x, x^2 ∂μ) = m) (p q : ℝ) :
    (∫ x, quart p q x ∂μ) = p*m + q*mFour μ := by
  have l := j (by fun_prop : Continuous (fun x : ℝ ↦ x^2))
  have r := j (by fun_prop : Continuous (fun x : ℝ ↦ x^4))
  rw [show (fun x ↦ quart p q x) = fun x ↦ p*x^2 + q*x^4 from rfl,
    integral_add (l.const_mul _) (r.const_mul _),integral_const_mul,integral_const_mul,e]
  rfl

theorem quart_shift {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    (a : μ.real univ = 1) (j : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f μ)
    (e : (∫ x, x^2 ∂μ) = m) (s : μ.map Neg.neg = μ) (p q r : ℝ) :
    (∫ x, quart p q (x+r) ∂μ) = quart (p+6*q*m) q r + (p*m + q*mFour μ) := by
  have F : Continuous (fun x ↦ quart p q (x+r)) := by unfold quart; fun_prop
  have R := integral_map (μ := μ) measurable_neg.aemeasurable F.measurable.aestronglyMeasurable
  rw [s] at R
  have E : (∫ x, quart p q (x+r) + quart p q (-x+r) ∂μ) =
      ∫ x, 2 * (quart (p+6*q*r^2) q x + quart p q r) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    unfold quart
    ring
  have B : Continuous (quart (p+6*q*r^2) q) := by unfold quart; fun_prop
  have U : Continuous (fun x ↦ quart p q (-x+r)) := F.comp continuous_neg
  rw [integral_add (j F) (j U),← R,integral_const_mul,
    integral_add (j B) (integrable_const _),integral_const,a,one_smul,
    quart_average @j e] at E
  unfold quart at *
  linarith only [E]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem law_four : mFour u.law ≤ 0.005*u.V := by
  have h : mFour u.law ≤ ∫ z, 0.0025*z^2 ∂u.law := by
    refine integral_mono_ae (law_int d (by fun_prop)) (law_int d (by fun_prop)) ?_
    filter_upwards [d.support] with z hz
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hz : |z| < 1/20).le 2
    rw [sq_abs] at H
    linarith only [mul_le_mul_of_nonneg_right H (sq_nonneg z)]
  rw [integral_const_mul,d.moment] at h
  linarith only [h]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.k_int
#check @Reserve.quart_average
#check @Reserve.quart_shift
#check @Reserve.law_four
#print axioms Reserve.k_int
#print axioms Reserve.quart_average
#print axioms Reserve.quart_shift
#print axioms Reserve.law_four
