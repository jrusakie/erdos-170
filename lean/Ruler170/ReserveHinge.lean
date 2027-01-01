module

public import Ruler170.ReserveSign

/-! Una tangente mayorante para el único tramo de pérdida. -/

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



def hinge (b : ℝ) : Test :=
  ⟨fun x ↦ max (min (b-x-0.086) 1) 0, by
    refine ⟨by fun_prop,1,fun x ↦ ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (min_le_right _ _) zero_le_one⟩

theorem hinge_ge (b x : ℝ) : 0 ≤ (hinge b).val x := le_max_right _ _

theorem hinge_eq {b x : ℝ} (h : b-0.16 ≤ x) :
    (hinge b).val x = max (b-x-0.086) 0 := by
  change max (min (b-x-0.086) 1) 0 = _
  rw [min_eq_left (by linarith only [h])]

theorem tangent {b x c : ℝ} (l : 0.16019 ≤ b) (p : 0 ≤ c) (q : c ≤ 0.004679) :
    c*(3.856257 + 9.1573*(b-x)) ≤ 3.95*x^2 + c*(135*max (b-x-0.086) 0) := by
  have H : 0.004679*(3.856257 + 9.1573*(b-x) - 135*max (b-x-0.086) 0) ≤
      3.95*x^2 := by
    linarith only [sq_nonneg (x-0.07419),l,le_max_left (b-x-0.086) 0,le_max_right (b-x-0.086) 0]
  have F := mul_le_mul_of_nonneg_left H p
  have G := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 3.95*x^2)
  linarith only [F,G]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem point_loss {x c : ℝ} (h : x ∈ Icc (u.b-0.16) 1.2) (p : 0 ≤ c) (q : c ≤ 0.004679) :
    c*(3.856257*(stepBelow u.b).val x + 9.1573*max (u.b-x) 0) ≤
      (defectW u).val x + c*(135*(hinge u.b).val x) := by
  rw [stepBelow_eq,hinge_eq h.1]
  split
  · next a =>
      have l := (begin_bound d).1
      rw [defect_before (extended d) (by linarith only [l,h.1]) a,
        max_eq_left (sub_nonneg.mpr a.le),mul_one]
      linarith only [before_bound d ⟨h.1,a⟩,tangent (x := x) l p q]
  next a =>
    have r := le_of_not_gt a
    rw [defect_zero (extended d) ⟨r,h.2⟩,max_eq_right (sub_nonpos.mpr r),
      max_eq_right (by linarith only [r])]
    simp

theorem jensen {x : ℝ} :
    max (u.b-x) 0 ≤ ∫ z, max (u.b-(x-z)) 0 ∂u.law := by
  refine max_le ?_ (integral_nonneg (fun _ ↦ le_max_right _ _))
  have i : Integrable (fun z : ℝ ↦ z) u.law := Gap.law_int d continuous_id
  have L : (∫ z, (u.b-x) + z ∂u.law) ≤ ∫ z, max (u.b-(x-z)) 0 ∂u.law := by
    refine integral_mono ((integrable_const _).add i) (Gap.law_int d (by fun_prop)) ?_
    intro z
    change u.b-x+z ≤ _
    rw [show u.b-x+z = u.b-(x-z) by ring]
    exact le_max_left _ _
  rwa [integral_add (integrable_const _) i,integral_const,smul_eq_mul,d.mass,one_mul,
    Wide.law_zero d,add_zero] at L

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.tangent
#check @Reserve.point_loss
#check @Reserve.jensen
#print axioms Reserve.tangent
#print axioms Reserve.point_loss
#print axioms Reserve.jensen
