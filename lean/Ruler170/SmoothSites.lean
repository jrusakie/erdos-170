module

public import Ruler170.SmoothRamp

/-! Los tres costes de cambio de pendiente con posiciones de la referencia fija. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Ruler170.Stationary

def NearKnot (b : ℝ) := 0.16019 ≤ b ∧ b ≤ edge knot

theorem knot_box : edge knot ∈ Icc (0.16019:ℝ) 0.1602 := by norm_num [edge,knot,B]

theorem basis_knot (β : ℝ) : NearKnot (basis β).b := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  rw [basis,basis_exists.choose_spec S P]
  change NearKnot b
  have H := E.arc.locate S
  rw [NearKnot,knot_eq]
  refine ⟨?_,(sub_pos.mp H.2.2.1).le⟩
  have Q : 0.160191 ≤ b₀ := by norm_num [b₀]
  linarith only [Q,H.2.2.2]

theorem site_weights {b : ℝ} (h : NearKnot b) :
    Borel.weight b (edge knot) ∈ Icc 0.055 0.0551 ∧
    0.055 ≤ Borel.weight b (edge (knot+knot)) ∧
    Borel.weight b (edge Spline.pivot) ∈ Icc 0.83 0.84 := by
  have A : Wide.Bracket 0.00001 1 1.001 0.99 1 := by
    apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]
  have L : Wide.Bracket 0.6795 15.1 15.2 0.06 0.07 := by
    apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]
  have R : Wide.Bracket 0.6797 15.1 15.2 0.06 0.07 := by
    apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]
  have J : 0.055 ≤ Borel.weight b (edge knot) :=
    (show (0.055:ℝ) = Borel.weight b b by simp [Borel.weight]).trans_le (weight_mono b h.2)
  have P : edge Spline.pivot = 1-edge knot := by norm_num [Spline.pivot,edge,knot,B]
  have T := knot_box.2
  have U := knot_box.1
  refine ⟨⟨J,?_⟩,J.trans (weight_mono b (edge_le.mpr (Nat.le_add_right _ _))),?_,?_⟩
  · have E := (exp_le_exp.mpr (show 4*(edge knot-b) ≤ 4*0.00001 by
      linarith only [T,h.1])).trans A.up.2
    rw [Borel.weight]
    linarith only [E]
  · have E := L.up.1.trans (exp_le_exp.mpr (show 4*0.6795 ≤ 4*(edge Spline.pivot-b) by
      linarith only [P,T,h.2]))
    rw [Borel.weight]
    linarith only [E]
  have E := (exp_le_exp.mpr (show 4*(edge Spline.pivot-b) ≤ 4*0.6797 by
    linarith only [P,U,h.1])).trans R.up.2
  rw [Borel.weight]
  linarith only [E]

def corners (b w t z : ℝ) (j k : Law.Trio) :=
  motion b w t (edge knot) (Spline.coef j.first) (Spline.coef k.first) z +
  motion b w t (edge (knot+knot)) (Spline.coef j.middle) (Spline.coef k.middle) z +
  motion b w t (edge Spline.pivot) (Spline.coef j.last) (Spline.coef k.last) z

theorem corner_size {b t z : ℝ} (w : ℝ) {j k : Law.Trio}
    (h : NearKnot b) (t0 : 0 ≤ t) (hz : |z| ≤ 0.055) (d : Law.Bounds j k) :
    Size (corners b w t z j k) (2*5.91*|z| * √|z|) := by
  obtain ⟨F,M,L⟩ := site_weights h
  have E {x y : ℝ} (a : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
  have A := motion_size b w (c := edge knot) (a := Spline.coef j.first)
    (e := Spline.coef k.first) hz t0 (by norm_num : (0:ℝ) ≤ 10.13) (by norm_num : (0:ℝ) ≤ 0.87)
    (by linarith only [E d.a₁,F.1]) (by
      linarith only [mul_le_mul (E d.e₁) F.2 (weight_pos _ _).le (sq_nonneg _)])
  have C := motion_size b w (c := edge (knot+knot)) (a := Spline.coef j.middle)
    (e := Spline.coef k.middle) hz t0 (by norm_num : (0:ℝ) ≤ 0.045) (le_refl 0)
    (by linarith only [E d.a₂,M]) (by rw [abs_nonpos_iff.mp d.e₂]; norm_num)
  have D := motion_size b w (c := edge Spline.pivot) (a := Spline.coef j.last)
    (e := Spline.coef k.last) hz t0 (by norm_num : (0:ℝ) ≤ 0.645) (by norm_num : (0:ℝ) ≤ 0.091)
    (by linarith only [E d.a₃,L.1]) (by
      linarith only [mul_le_mul (E d.e₃) L.2 (weight_pos _ _).le (sq_nonneg _)])
  apply ((A.add C).add D).mono
  linarith only [mul_nonneg (abs_nonneg z) (sqrt_nonneg |z|)]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.basis_knot
#check @Smooth.site_weights
#check @Smooth.corner_size
#print axioms Smooth.basis_knot
#print axioms Smooth.site_weights
#print axioms Smooth.corner_size
