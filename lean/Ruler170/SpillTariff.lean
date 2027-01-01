module

public import Ruler170.SpillBudget
import all Ruler170.DriftTransport

/-! Cota local de la reflexión y precio del desplazamiento sin regularidad de la ley. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

def overlap (t : ℝ) := if t < 0.2102 then 0 else cosh (2*(t-0.2102))

def tariff (t : ℝ) := exp (-2*t) + overlap t

theorem overlap_nonneg (t : ℝ) : 0 ≤ overlap t := by
  unfold overlap
  split
  · exact le_rfl
  exact (cosh_pos _).le

theorem pair_bound (t : ℝ) (f : ℝ → ℝ)
    (supp : ∀ x, f x ≠ 0 → 0.105103 ≤ x) (x : ℝ) :
    -overlap t * (f x ^ 2 + f (t-x) ^ 2) ≤
    exp (2*(x-(t-x))) * (f x*f (t-x)) +
    exp (2*((t-x)-(t-(t-x)))) * (f (t-x)*f (t-(t-x))) := by
  rw [sub_sub_cancel,show 2*((t-x)-x) = -(2*(x-(t-x))) by ring]
  have z : -overlap t * (f x ^ 2 + f (t-x) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (overlap_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases a : f x = 0
  · simp only [a,zero_mul,mul_zero,add_zero]
    simpa only [a] using z
  by_cases b : f (t-x) = 0
  · simp only [b,zero_mul,mul_zero,add_zero]
    simpa only [b] using z
  have L := supp x a
  have R := supp (t-x) b
  have P : cosh (2*(x-(t-x))) ≤ overlap t := by
    rw [overlap,ite_eq_right (by linarith only [L,R]),cosh_le_cosh]
    exact (abs_le.mpr ⟨by linarith only [L],by linarith only [R]⟩).trans (le_abs_self _)
  have F := mul_le_mul_of_nonneg_right P (add_nonneg (sq_nonneg (f x)) (sq_nonneg (f (t-x))))
  have U := mul_nonneg (cosh_pos (2*(x-(t-x)))).le (sq_nonneg (f x + f (t-x)))
  rw [cosh_eq] at F U
  linarith only [F,U]

variable {k : Tilt} (p : Profiles k) (s : Setting)

theorem one (h : p.Even) (i : Fin 2) (t : ℝ) :
    -(overlap t * Spectral.weight (s.components p.T i)) ≤
      dot (s.components p.T i) (p.high s (mirrorAt t (residual s)) i) := by
  apply averaged (t := t) (Shares.prod (s.valid _ i) (p.high_valid s _ i)) (s.regular p.T i).second
  intro x
  rw [p.reflected_dot s h i t x,p.reflected_dot s h i t (t-x)]
  exact pair_bound t _ (p.support_left s i) x

theorem mirror (h : p.Even) (t : ℝ) :
    -(overlap t * Shares.power (s.components p.T)) ≤
      (right s.R (mean k.H s.sourceTest)).val t := by
  rw [p.reflected_pair,Shares.power,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ ↦ one p s h i t

theorem lag (h : p.Even) (d : LocalBounds s.a s.b s.μ) (w : Corners s) (t : ℝ) :
    -(tariff t * Shares.power (s.components p.T)) ≤ (both s.R (s.tests_core_five d k w).L).val t := by
  change -((exp (-2*t)+overlap t) * Shares.power (s.components p.T)) ≤
    (slice s.R (s.tests_core_five d k w).L).val t + (right s.R (mean k.H s.sourceTest)).val t
  rw [add_mul,neg_add]
  exact add_le_add (p.lag_core_five s d w le_rfl) (mirror p s h t)

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @pair_bound
#check @lag
#print axioms pair_bound
#print axioms lag
