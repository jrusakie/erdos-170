module

public import Ruler170.ShiftChordIntegral

/-! Coste ponderado del único salto de pendiente, común a todas las bandas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

def peak (c v : ℝ) :=
  (2*8.3*v*c+c^2*(√(2*v)/2))*0.0426

theorem peak_nonneg {c v : ℝ} (p : 0 ≤ c) (h : 0 ≤ v) : 0 ≤ peak c v := by
  unfold peak
  positivity

theorem pivot_low : (0.8398:ℝ) ≤ edge Spline.pivot := by
  norm_num [edge,Spline.pivot,Ruler170.Enclose.knot,B]

theorem br_peak : Bracket 0.7898 23.54 23.57 0.0423 0.0426 := by
  apply Bracket.of_approx <;> norm_num [approx]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem exp_bump (x : ℝ) :
    bump u (edge Spline.pivot) x * exp (-4*x) ≤ 0.0426*bump u (edge Spline.pivot) x := by
  rw [mul_comm]
  rcases le_or_gt 0.7898 x with l|l
  · have h := (exp_le_exp.mpr (by linarith only [l] : -4*x ≤ -4*0.7898)).trans br_peak.down.2
    exact mul_le_mul_of_nonneg_right h (bump_nonneg ..)
  have e : bump u (edge Spline.pivot) x = 0 := by
    unfold bump
    rw [integral_eq_zero_of_ae,zero_div]
    filter_upwards [d.support] with z hz
    refine outside _ _ _ (fun h ↦ ?_)
    have b : |z| ≤ 0.05 := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    linarith only [l,h.1,b,pivot_low]
  rw [e,mul_zero,mul_zero]

theorem peak_cost {x k c y m : ℝ} (p : 0 ≤ c) (hk : c = 0 ∨ k = -4)
    (q : m ≤ 8.3) (e : |y| ≤ m*u.V + c*bump u (edge Spline.pivot) x) :
    y^2 * exp (k*x) ≤ m^2 * u.V^2 * exp (k*x) + peak c u.V * bump u (edge Spline.pivot) x := by
  have v := Gap.law_pos d
  let t := bump u (edge Spline.pivot) x
  have n : 0 ≤ t := bump_nonneg ..
  have r : t ≤ √(2*u.V)/2 := bump_le d _ _
  have s := pow_le_pow_left₀ (abs_nonneg y) e 2
  rw [sq_abs] at s
  change y^2 ≤ (m*u.V+c*t)^2 at s
  let a := 2*8.3*u.V*c+c^2*(√(2*u.V)/2)
  have j : y^2 ≤ m^2*u.V^2 + a*t := by
    dsimp only [a]
    linarith only [s, mul_le_mul_of_nonneg_right q (mul_nonneg (mul_nonneg v p) n),
      mul_le_mul_of_nonneg_right r (mul_nonneg (sq_nonneg c) n)]
  refine (mul_le_mul_of_nonneg_right j (exp_pos (k*x)).le).trans ?_
  rw [add_mul]
  apply add_le_add le_rfl
  rcases hk with h|h
  · dsimp only [a,peak]
    rw [h]
    simp
  rw [h,mul_assoc]
  have z : 0 ≤ a := by unfold a; positivity
  exact (mul_le_mul_of_nonneg_left (exp_bump d x) z).trans_eq (mul_assoc _ _ _).symm

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.pivot_low
#check @Shift.exp_bump
#check @Shift.peak_cost
#print axioms Shift.pivot_low
#print axioms Shift.exp_bump
#print axioms Shift.peak_cost
