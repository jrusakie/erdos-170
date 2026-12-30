module

public import Ruler170.ShiftPeak

/-! Coste de una banda a partir de las dos cotas en cada extremo. -/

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

structure AtEnd (w : Spline.Zone) (x k h e : ℝ) : Prop where
  place : x ∈ Icc (0.05:ℝ) 1.11
  bounded : h ∈ Icc (0:ℝ) 8.3
  low : Spline.line w.lower x + 0.001 ≤ h
  high : Spline.line w.upper x + 0.001 ≤ h
  expo : exp (k*x) ≤ e

def Ticket (w : Spline.Zone) (k p : ℝ) :=
  Spline.start w.lo < Spline.start w.hi ∧
  ∃ h j l r : ℝ, AtEnd w (Spline.start w.lo) k h l ∧
    AtEnd w (Spline.start w.hi) k j r ∧
    charge (Spline.start w.lo) (Spline.start w.hi) (h^2) (j^2) l r ≤ p

def flow (u : Front) (f : Test) (k c x : ℝ) :=
  (mean u.law f-f).val x ^ 2 * exp (k*x) - peak c u.V * bump u (edge Spline.pivot) x

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem flow_int (f : Test) (k c a b : ℝ) :
    IntervalIntegrable (flow u f k c) volume a b := by
  refine (Wide.flux_int _ _ _ _).sub ?_
  exact ⟨(bump_int d _ _ _).const_mul _,(bump_int d _ _ _).const_mul _⟩

theorem flow_bound {f : Test} {q : Spline.Data} {i : ℤ}
    (e : Spline.Accurate f.val q i) {c k : ℝ} (hj : |Spline.coef i| ≤ c)
    (hk : c = 0 ∨ k = -4) (hv : (1e-7:ℝ) ≤ u.V)
    {g : List Spline.Zone} (b : Spline.Bounded q g)
    {w : Spline.Zone} (hw : w ∈ g) {x h j l r : ℝ}
    (ab : Spline.start w.lo < Spline.start w.hi)
    (p : AtEnd w (Spline.start w.lo) k h l)
    (t : AtEnd w (Spline.start w.hi) k j r)
    (part : x ∈ Icc (Spline.start w.lo) (Spline.start w.hi)) :
    flow u f k c x ≤ u.V^2 * (mix (h^2) (j^2) (frac (Spline.start w.lo) (Spline.start w.hi) x) *
      mix l r (frac (Spline.start w.lo) (Spline.start w.hi) x)) := by
  have E := local_estimate d e hj hv b hw
    ⟨p.place.1.trans part.1,part.2.trans t.place.2⟩ part
    (line_bound ab part p.low t.low) (line_bound ab part p.high t.high)
  have s := frac_mem ab part
  have a := peak_cost d ((abs_nonneg _).trans hj) hk (mix_cap s p.bounded t.bounded).2 E
  unfold flow
  refine (sub_le_iff_le_add.mpr a).trans ?_
  rw [mul_comm _ (u.V^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (square_mix s h j)
    (exp_mix ab part p.expo t.expo) (exp_pos _).le
    ((sq_nonneg _).trans (square_mix s h j))) (sq_nonneg _)

theorem flow_pay {f : Test} {q : Spline.Data} {i : ℤ}
    (e : Spline.Accurate f.val q i) {c k : ℝ} (hj : |Spline.coef i| ≤ c)
    (hk : c = 0 ∨ k = -4) (hv : (1e-7:ℝ) ≤ u.V)
    {g : List Spline.Zone} (b : Spline.Bounded q g)
    {w : Spline.Zone} (hw : w ∈ g) {v : ℝ} (t : Ticket w k v) :
    (∫ x in Spline.start w.lo..Spline.start w.hi, flow u f k c x) ≤ u.V^2 * v := by
  obtain ⟨ab,h,j,l,r,p,a,cost⟩ := t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (sq_nonneg _))
  rw [← charge_eq ab,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ab.le (flow_int d f k c _ _) ?_
    (fun x hx ↦ flow_bound d e hj hk hv b hw ab p a hx)
  apply Continuous.intervalIntegrable
  have z := (sub_pos.mpr ab).ne'
  unfold mix frac
  fun_prop

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.flow_int
#check @Shift.flow_bound
#check @Shift.flow_pay
#print axioms Shift.flow_int
#print axioms Shift.flow_bound
#print axioms Shift.flow_pay
