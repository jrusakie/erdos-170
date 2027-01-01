module

public import Ruler170.GapSplice

/-! Polinomios en potencias divididas con una constante de ajuste en la rama negativa. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

namespace Curve

def pol (p : List ℤ) (x : ℝ) := Jets.E p x / 10^30

theorem poly_cont (p : List ℤ) : Continuous (pol p) :=
  (Jets.E_cont p).div_const _

theorem diff (p : List ℤ) (x : ℝ) : HasDerivAt (pol p) (pol p.tail x) x := by
  cases p with
  | nil => exact hasDerivAt_const x (0:ℝ) |>.congr_deriv (by simp [pol,Jets.E,Jets.val])
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [pol,Jets.E,Jets.val])
  | cons a p => exact (Jets.E_D a p x).div_const _

theorem back (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun y ↦ pol p (-y)) (-pol p.tail (-x)) x := by
  have E := (diff p (-x)).comp x (hasDerivAt_id' x).neg
  rw [mul_neg_one] at E
  exact E

def across (p n : List ℤ) := splice 0 (fun x ↦ pol n (-x) - pol n 0 + pol p 0) (pol p)
def slopeAt (p n : List ℤ) := splice 0 (fun x ↦ -pol n.tail (-x)) (pol p.tail)
def second (p n : List ℤ) := splice 0 (fun x ↦ pol n.tail.tail (-x)) (pol p.tail.tail)

theorem across_cont (p n : List ℤ) : Continuous (across p n) :=
  splice_cont ((((poly_cont n).comp continuous_neg).sub continuous_const).add continuous_const)
    (poly_cont p) (by simp)

theorem across_link (p n : List ℤ) : Link (across p n) (slopeAt p n) := by
  intro x hx _
  apply splice_deriv hx _ (diff p x)
  exact ((back n x).sub_const _).add_const _

theorem slope_cont {p n : List ℤ} (w : pol p.tail 0 + pol n.tail 0 = 0) :
    Continuous (slopeAt p n) := by
  apply splice_cont ((poly_cont n.tail).comp continuous_neg).neg (poly_cont p.tail)
  simp only [Function.comp_apply,Pi.neg_apply,neg_zero]
  linarith only [w]

theorem slope_link (p n : List ℤ) : Link (slopeAt p n) (second p n) := by
  intro x hx _
  apply splice_deriv hx _ (diff p.tail x)
  have D := (back n.tail x).neg
  rw [neg_neg] at D
  exact D

def extra (p : List ℤ) := splice b₀ (fun _ ↦ 0) (fun x ↦ pol p (x-b₀))

theorem extra_cont {p : List ℤ} (w : pol p 0 = 0) : Continuous (extra p) :=
  splice_cont continuous_const ((poly_cont p).comp (continuous_id'.sub continuous_const))
    (by simpa using w.symm)

theorem extra_link (p : List ℤ) : Link (extra p) (extra p.tail) := by
  intro x _ hx
  apply splice_deriv hx (hasDerivAt_const _ _)
  have D := (diff p (x-b₀)).comp x ((hasDerivAt_id' x).sub_const b₀)
  rw [mul_one] at D
  exact D

theorem extra_zero {p : List ℤ} (w : pol p 0 = 0) {x : ℝ} (h : x ≤ b₀) :
    extra p x = 0 := by
  rcases h.eq_or_lt with h|h
  · rw [h,extra,splice,ite_eq_left le_rfl,sub_self,w]
  exact ite_eq_right h.not_ge

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.slope_link
#check @Gap.Curve.extra_link
#check @Gap.Curve.extra_zero
#print axioms Gap.Curve.slope_link
#print axioms Gap.Curve.extra_link
#print axioms Gap.Curve.extra_zero
