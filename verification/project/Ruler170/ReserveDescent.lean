module

public import Ruler170.ReserveThirdJoint

/-! Un error aditivo en una corona y una diferencia cúbica dan una cota cuadrática hasta cero. -/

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


theorem descend (f : ℝ → ℝ) {r : ℝ} (hr : 2e-8 ≤ r)
    (origin : f 0 = 0)
    (coarse : ∀ t ∈ Icc (0:ℝ) r, f t ≤ 1e-24)
    (step : ∀ t ∈ Icc (0:ℝ) 1e-8, 4*f t ≤ f (2*t) + 200*t^3)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) r) : f t ≤ 0.00001*t^2 := by
  have B {s : ℝ} (l : 1e-8 ≤ s) (h : s ≤ r) : f s ≤ 1e-8*s^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1e-8) l 2
    linarith only [H,coarse s ⟨by linarith only [l],h⟩]
  have C {s : ℝ} (l : 1e-8 ≤ s) (h : s ≤ 2e-8) :
      f s + 50*s^3 ≤ 0.00001*s^2 := by
    linarith only [B l (h.trans hr),mul_le_mul_of_nonneg_right h (sq_nonneg s),sq_nonneg s]
  have D (n : ℕ) {s : ℝ} (l : 0 < s) (h : s ≤ 2e-8) (v : 1e-8 ≤ 2^n*s) :
      f s + 50*s^3 ≤ 0.00001*s^2 := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,one_mul] at v
      exact C v h
    | succ n ih =>
      rcases le_total 1e-8 s with m|m
      · exact C m h
      rw [pow_succ,mul_assoc] at v
      linarith only [step s ⟨l.le,m⟩,ih (s := 2*s) (by positivity) (by linarith only [m]) v]
  rcases ht.1.eq_or_lt with q|q
  · rw [← q,origin]
    norm_num
  rcases le_total 1e-8 t with p|p
  · linarith only [B p ht.2,sq_nonneg t]
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1e-8/t) (by norm_num : (1:ℝ) < 2)
  linarith only [D n q (by linarith only [p]) ((div_lt_iff₀ q).mp h).le,pow_nonneg q.le 3]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.descend
#print axioms Reserve.descend
