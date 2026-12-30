module

public import Ruler170.ReserveSlackEdge

/-! El triángulo de la holgura se integra antes de cobrar el cuarto momento. -/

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


def triangleCost (r x : ℝ) := 2.56*(r-x)*rise x

theorem triangle_area (r : ℝ) :
    (∫ x in (0:ℝ)..r, triangleCost r x) ≤ quart 0.00121 2.2 r := by
  let P (x : ℝ) := 0.57728*((r/2)*x^2 + ((5.61*r-1)/3)*x^3 - (5.61/4)*x^4)
  have D (x : ℝ) : HasDerivAt P (triangleCost r x) x := by
    have H := hasDerivAt_id' x
    unfold P
    convert ((((H.pow 2).const_mul (r/2)).add ((H.pow 3).const_mul ((5.61*r-1)/3))).sub
      ((H.pow 4).const_mul (5.61/4))).const_mul 0.57728 using 1
    unfold triangleCost rise
    ring
  have C : Continuous (triangleCost r) := by unfold triangleCost rise; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ D x)
    (C.intervalIntegrable _ _)]
  unfold P quart
  linarith only [sq_nonneg (r-40*r^2),sq_nonneg r,sq_nonneg (r^2)]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem cross_price {r : ℝ} (h : r ∈ Icc (0:ℝ) 0.16) :
    (crossing u).val (-r) ≤ quart 0.00121 2.2 r := by
  have j := h.1
  let a := u.b-r
  let F (y : ℝ) := triangleCost r (y-a)
  have I : IntegrableOn F (Icc a u.b) :=
    (show Continuous F by unfold F triangleCost rise; fun_prop).integrableOn_Icc
  rw [crossing_at]
  refine (integral_mono (Borel.product (sigma_int u) (shift (-r) (frontCost u)))
    (I.integrable_indicator measurableSet_Icc) ?_).trans ?_
  · intro y
    change (sigma u).val y * (frontCost u).val (y- -r) ≤ (Icc a u.b).indicator F y
    by_cases q : y ∈ Icc a u.b
    · rw [indicator_of_mem q]
      have g : u.b ≤ y- -r := by unfold a at q; linarith only [q.1]
      have l : 0 ≤ y := by unfold a at q; linarith only [q.1,(begin_bound d).1,h.2]
      apply (mul_le_mul (sigma_before d l q.2)
        (cost_rise d g (by linarith only [q.2,h.2])) (cost_nonneg d _)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr q.2))).trans_eq
      unfold F a triangleCost
      rw [show r-(y-(u.b-r)) = u.b-y by ring,show y-(u.b-r) = y- -r-u.b by ring]
    rw [indicator_of_notMem q]
    rcases le_or_gt u.b y with g|g
    · rw [sigma_right d g,zero_mul]
    have m : y < a := lt_of_not_ge (fun e ↦ q ⟨e,g.le⟩)
    rw [cost_below (by unfold a at m; linarith only [m]),mul_zero]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show a ≤ u.b from sub_le_self _ j)]
  unfold F
  rw [intervalIntegral.integral_comp_sub_right,sub_self,show u.b-a = r by unfold a; ring]
  exact triangle_area r

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.triangle_area
#check @Reserve.cross_price
#print axioms Reserve.triangle_area
#print axioms Reserve.cross_price
