module

public import Ruler170.NearLinear

/-! Cancelación de los términos cruzados del peso al sumar dos desplazamientos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


theorem tilt {z : ℝ} (h : |z| ≤ 0.055) : cosh (4*z)-1 ≤ 9*z^2 := by
  have K := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (abs_nonneg (2*z)))
    (tanh_form (abs_nonneg (2*z))) 2
  rw [← abs_sinh,sq_abs,cosh_abs,mul_pow,sq_abs,cosh_sq] at K
  have A := pow_le_pow_left₀ (abs_nonneg z) h 2
  rw [sq_abs] at A
  rw [show 4*z=2*(2*z) by ring,cosh_two_mul,cosh_sq]
  linarith only [K,mul_le_mul_of_nonneg_right A (sq_nonneg (sinh (2*z))),sq_nonneg z]

theorem weighted_pair (a b : ℝ) {z : ℝ} (h : |z| ≤ 0.055) :
    (a*exp (-2*z)+b*exp (2*z))^2 + (a*exp (-2*(-z))+b*exp (2*(-z)))^2 ≤
      2*(a+b)^2 + 2*(9*z^2)*(a^2+b^2) := by
  have Q (u : ℝ) : (a*exp (-2*u)+b*exp (2*u))^2 =
      a^2*exp (-4*u)+b^2*exp (4*u)+2*a*b := by
    simpa only [Law.swing,neg_mul,sub_neg_eq_add,neg_sq,mul_neg] using Law.swing_sq a (-b) u
  rw [Q,Q,neg_mul_neg,mul_neg,← neg_mul]
  have C := mul_le_mul_of_nonneg_right (tilt h) (add_nonneg (sq_nonneg a) (sq_nonneg b))
  rw [cosh_eq,← neg_mul] at C
  linarith only [C]

def translatedPower (u : Front) (t w z x : ℝ) :=
  traceAt u t w z (x+z)^2 + proxy x ^ 2 - 2*(proxy x * traceAt u t w z x)

variable {u : Front} {s : Setup} {t w z x : ℝ}

theorem Data.one_shift (d : Data u s) (h : t ∈ Icc u.b 0.30) (q : |z| ≤ 0.055)
    (p : w ≤ 0.055) (x : ℝ) :
    traceAt u t w z (x+z)^2 ≤ (F u t x * exp (-2*z)+G u t x * exp (2*z))^2 := by
  by_cases a : x+z ∈ Icc (u.b-w) (1+w)
  · rw [d.translated h q p a]
  rw [trace_off a,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem quota_enough (t z : ℝ) :
    maximumCost t + 9*z^2*2 + limitLine t z ≤ quota t z ^ 2 := by
  unfold maximumCost limitLine quota tollEcho
  split <;> rw [add_sq,mul_pow,sq_abs] <;> linarith only [sq_nonneg z,abs_nonneg z]

theorem Data.mix (d : Data u s) (h : t ∈ Icc u.b 0.30) (q : |z| ≤ 0.055)
    (n : 0 ≤ w) (p : w ≤ 0.055) :
    Paid (fun x ↦ translatedPower u t w z x + translatedPower u t w (-z) x)
      (2*quota t z ^ 2) := by
  have H := ((d.cost h).add ((d.parts h).scale
    (show (0:ℝ) ≤ 9*z^2 by positivity))).add (d.linear h q n)
  refine (H.scale (by norm_num : (0:ℝ) ≤ 2)).mono ?_
    (mul_le_mul_of_nonneg_left (quota_enough t z) (by norm_num))
  intro x _
  have K := (add_le_add (d.one_shift h q p x)
    (d.one_shift h ((abs_neg _).trans_le q) p x)).trans (weighted_pair _ _ q)
  unfold translatedPower linearLoss
  linarith only [K]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.tilt
#check @NearPrice.weighted_pair
#check @NearPrice.quota_enough
#check @NearPrice.Data.mix
#print axioms NearPrice.tilt
#print axioms NearPrice.weighted_pair
#print axioms NearPrice.quota_enough
#print axioms NearPrice.Data.mix
