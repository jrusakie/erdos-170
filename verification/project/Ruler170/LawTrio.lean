module

public import Ruler170.LawRegular

/-! Los tres cambios de pendiente en las dos componentes regulares. -/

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

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

structure Trio where
  first : ℤ
  middle : ℤ
  last : ℤ

def trio (j : Trio) (x : ℝ) :=
  Spline.coef j.first * Polygon.hinge (edge knot) x +
  Spline.coef j.middle * Polygon.hinge (edge (knot+knot)) x +
  Spline.coef j.last * Polygon.hinge (edge Spline.pivot) x

structure Bounds (a e : Trio) : Prop where
  a₁ : |Spline.coef a.first| ≤ 2.03
  e₁ : |Spline.coef e.first| ≤ 3.16
  a₂ : |Spline.coef a.middle| ≤ 0.009
  e₂ : |Spline.coef e.middle| ≤ 0
  a₃ : |Spline.coef a.last| ≤ 0.5
  e₃ : |Spline.coef e.last| ≤ 0.084

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

def corner (d : Domain (exactSource A Z) u) (j : Trio) :=
  Spline.coef j.first • shift (edge knot) (pulse d) +
  Spline.coef j.middle • shift (edge (knot+knot)) (pulse d) +
  Spline.coef j.last • shift (edge Spline.pivot) (pulse d)

include d

theorem trio_power {k : Tilt} (p : Profiles k) (v : p.Even) (m : pulses p u ≤ 8.1e-9)
    {a e : Trio} (c : Bounds a e) :
    Shares.power (contours p u.b (corner d a) (-corner d e)) ≤ 0.0012^2 := by
  obtain ⟨w,S⟩ := d.stationary
  have b : u.b ≤ edge knot := by
    rw [knot_eq]
    exact (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  have f := single d p v m b (by norm_num [edge,knot,B]) c.a₁ c.e₁
    (R := 112.36) (by norm_num) (by norm_num)
  have g := single d p v m (b.trans (edge_le.mpr (Nat.le_add_right knot knot)))
    (by norm_num [edge,knot,B]) c.a₂ c.e₂ (R := 0.0025) (by norm_num) (by norm_num)
  have j := single d p v m (b.trans (show edge knot ≤ edge Spline.pivot by
      norm_num [edge,knot,Spline.pivot,B])) (by norm_num [edge,knot,Spline.pivot,B])
    c.a₃ c.e₃ (R := 5.29) (by norm_num) (by norm_num)
  have P := power_sum (site_valid p _ _ _ _ _) (site_valid p _ _ _ _ _)
    (a := 0.000954) (b := 0.0000045) (by norm_num) (by norm_num)
    (f.trans (by norm_num)) (g.trans (by norm_num))
  have T := power_sum (fun i ↦ plus (site_valid p _ _ _ _ _ i) (site_valid p _ _ _ _ _ i))
    (site_valid p _ _ _ _ _) (b := 0.000207) (by norm_num) (by norm_num) P
    (j.trans (by norm_num))
  have negMul (y : ℝ) (h : Test) : -(y • h) = (-y) • h := by
    apply Subtype.ext
    funext x
    exact (neg_mul y (h.val x)).symm
  simp only [corner,neg_add,negMul,contours_add]
  apply le_trans T
  norm_num

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.trio_power
#print axioms Law.trio_power
