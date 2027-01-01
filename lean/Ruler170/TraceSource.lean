module

public import Ruler170.TraceGeometryTests

/-!
# Reference tests independent of all competitors

Unsmoothed functions W,Y and the two exact directions are selected
once. The only invocation of the stationary equations in these tests
uses a solution and its variation.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

structure Source where
  plan : Plan
  axes : Axes
  W : Test
  Y : Test

namespace Source
variable (B : Source)

def atRecipe (a b : ℝ) (h p : ℝ → ℝ) : Recipe :=
  ⟨b,Stationary.mass a h,h,p,B.W.val,B.Y.val,B.axes⟩

def endpoint (b : ℝ) (h p : ℝ → ℝ) (r : ℝ) :=
  (∀ t ∈ Icc b 1.2, 0 ≤ B.W.val t - r * B.Y.val t) ∧
  ∀ t ∈ Icc b 1,
    1.3 * (Borel.weight b t * (1/0.6219 - (h t + r*p t))) ≤ B.W.val t - r*B.Y.val t

structure Static (a b : ℝ) (h p : ℝ → ℝ) : Prop where
  fit : B.plan.Precision (B.atRecipe a b h p)
  residual : ResidualTests b h p
  even : ∀ t, B.W.val (-t) = B.W.val t
  leftW : ∀ t, |t| < b → B.W.val t = 0
  leftY : ∀ t, t < b → B.Y.val t = 0
  low : B.endpoint b h p (-0.0048)
  high : B.endpoint b h p 0.0089
  order : MonotoneOn B.W.val (Icc b (b+0.11))
  extend : ∀ x ∈ Icc b 1.2, a*B.W.val x + (∫ y, h y * B.W.val (x-y)) = 1

structure Ready : Prop where
  geometry : B.plan.Geometry
  model : ∀ a b h w p, Stationary.Solution a b h w → Stationary.Variation a b h p →
    B.Static a b h p

variable {B} (u : B.Ready) (s : Setting)

def corners : Corners s :=
  let v := u.model s.a s.b s.h s.w s.p s.sol s.slope
  ⟨B.W,B.Y,v.even,v.leftW,v.leftY,v.low,v.high⟩

theorem data {h v p : ℝ → ℝ} (t : Stationary.Arc h v p) :
    B.plan.model.Data (regular s (corners u s) B.axes) B.plan.grid := by
  have H := (t.locate s.sol).2.2
  have E := u.model s.a s.b s.h s.w s.p s.sol s.slope
  exact B.plan.data _ (show Near s.b from ⟨s.b_pos,(sub_pos.mp H.1).le,H.2.1.le⟩)
    u.geometry E.fit

end Source
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Source.data
