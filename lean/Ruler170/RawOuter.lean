module

public import Ruler170.RawWeighted

/-! Comparación exterior desde el extremo izquierdo hasta la prolongación después de uno. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Stationary.Solution

structure Outer (n : ℤ) (s : Shape) : Prop where
  start : s.a = []
  one : s.safe unity = true
  rise : s.safe risePoly = true
  top : Verified (s.code unity) (walls 10 106 29000000)
  front : Verified (delta (Law.frontO n) s risePoly) (walls 10 100 290)
  back : Verified (delta (Law.backO n) s risePoly) (walls 100 106 290)

structure Inner (n : ℤ) (s : Shape) : Prop where
  stop : s.e = []
  one : s.safe unity = true
  fall : s.safe fallPoly = true
  top : Verified (s.code unity) (walls 10 106 19000000)
  front : Verified (delta (rightU n) s fallPoly) (walls 10 100 750)

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)
variable {n : ℤ} {s : Shape} {x : ℝ}

include S P in
theorem Outer.estimate (v : |Gap.Curve.coeff n| ≤ 0.01) (e : Outer n s)
    (hx : x ∈ Icc (-0.061:ℝ) 1.055) :
    |φ (basisOf S P (Gap.Curve.coeff n)) x - s.val x| ≤ 0.00017 ∧ |s.val x| ≤ 3 := by
  rcases lt_or_ge x 0.1 with h|h
  · have L : |x| < (basisOf S P (Gap.Curve.coeff n)).b := by
      have j := (Gap.solution_ends S P (Gap.Curve.coeff n)).start
      exact abs_lt.mpr ⟨by linarith only [hx.1,j],by linarith only [h,j]⟩
    rw [left_zero (Gap.solution_ends S P _) L,Shape.val,
      ite_eq_left (h.trans (by norm_num [b₀])),e.start]
    norm_num [ev,Enclose.eval]
  have r : x ∈ Icc (0.1:ℝ) 1.06 := ⟨h,by linarith only [hx.2]⟩
  have B := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have W := root_fit (sub_pos.mp B.1).le (B.2.1.le.trans (by norm_num)) r
  have H := (height e.one e.top r).trans (show _ ≤ (3:ℝ) by norm_num)
  refine ⟨W.first H ?_,H⟩
  have m : x ∈ Icc (0:ℝ) 2 := ⟨by linarith only [h],by linarith only [hx.2]⟩
  rcases le_or_gt x 1 with X|X
  · have D := error e.rise e.front (by norm_num; exact ⟨by linarith only [h],X⟩) m
    rw [Law.frontO_eq] at D
    exact (abs_sub_le _ _ _).trans ((add_le_add (Law.left_front S P (v.trans (by norm_num))
      ⟨m.1,X⟩) D).trans (by norm_num))
  have D := error e.rise e.back (by norm_num; exact ⟨X.le,by linarith only [hx.2]⟩) m
  rw [Law.backO_eq n m.1] at D
  exact (abs_sub_le _ _ _).trans ((add_le_add (Law.left_back S P v
    ⟨X.le,by linarith only [hx.2]⟩) D).trans (by norm_num))

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Outer.estimate
#print axioms RawPrice.Outer.estimate
