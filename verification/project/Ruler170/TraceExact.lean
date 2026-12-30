module

public import Ruler170.TraceRoots

/-!
# Exact one-variable profiles of a stationary recipe

The directed response enters in both orientations. The even
potential is averaged before applying the common normalisation.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def primary (c : Recipe) (r s : ℝ) :=
  (1/c.m - (c.W s+c.W (-s))/2 + r*(c.Y s+c.Y (-s)))/0.11

def secondary (c : Recipe) (r z : ℝ) := c.h z + r*c.p z

def truth (c : Recipe) (a r x y : ℝ) :=
  primary c r (x-y) * exp (-2*(x+y-2*c.b)) +
  secondary c r (x+y) * cosh (2*(x-y)) + 1/(2*a)*(pairKernel c.b).val x y

theorem primary_even (c : Recipe) (r s : ℝ) : primary c r (-s) = primary c r s := by
  rw [primary,primary,neg_neg,add_comm (c.W (-s)),add_comm (c.Y (-s))]

theorem primary_value (s : Setting) (w : Corners s) (A : Axes) (r z : ℝ) (p : 0 ≤ z)
    (b : 0 < s.b) : primary (recipe s w A) r z = (1/s.m - w.W.val z + r*w.Y.val z)/0.11 := by
  simp only [primary,recipe,w.even,w.leftY _ (show -z < s.b by linarith)]
  ring

theorem spatial_eq {c : Recipe} (u : c.Regular) (a r : ℝ) {x y : ℝ}
    (p : x ∈ mesh) (q : y ∈ mesh) :
    (u.spatial a r).val x y = truth c a r x y := by
  simp only [Recipe.Regular.spatial,Array2.sym,Recipe.Regular.raw,Recipe.Regular.base,
    Recipe.Regular.direction,Array2.scale,Array2.add,diff_val c.b p q,diff_val c.b q p,
    line_val c.b p q,line_val c.b q p,fixed_val,truth,primary,secondary,pairKernel]
  rw [cosh_eq,show -(x-y) = y-x by ring]
  simp only [add_comm y x,show 2*(y-x) = -(2*(x-y)) by ring]
  ring

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.spatial_eq
