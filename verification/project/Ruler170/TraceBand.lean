module

public import Ruler170.TraceEntries

/-!
# The exact entries of the compact Fourier operator

Unlike the bound for the gradient, the second difference for this
entry has a positive sign at both extreme points.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Spectral Ruler170.Shares
open FourierTransform
open scoped ComplexInnerProductSpace

namespace Band

def compressed (i j : Cell) :=
  (H (lag i j+dx) - 2*H (lag i j) + H (lag i j-dx)) / dx

theorem col (i : Cell) (x : ℝ) :
    column i x = (G (x-edge i) - G (x-edge (i.val+1))) / √dx := by
  rw [column,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (fun u _ ↦ G_diff u) (continuous.intervalIntegrable _ _)]

theorem contG : Continuous G :=
  continuous_iff_continuousAt.mpr fun x ↦ (G_diff x).continuousAt

theorem rowH (i : Cell) (y : ℝ) :
    localInt (fun x ↦ G (x-y)) i = H (edge (i.val+1)-y) - H (edge i-y) := by
  rw [localInt,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := H) (fun u _ ↦ H_diff u) (contG.intervalIntegrable _ _)]

theorem cells (i j : Cell) : kernelB.operator.entry i j = compressed i j := by
  have E : kernelB.eval (unit j) =
      fun x ↦ (G (x-edge j) - G (x-edge (j.val+1))) / √dx :=
    funext fun x ↦ (unit_eq j x).trans (col j x)
  have I (t : ℝ) : Continuous (fun x ↦ G (x-t)) := contG.comp (continuous_id.sub continuous_const)
  rw [Trace.entry,E,localInt,intervalIntegral.integral_div,div_div,
    Real.mul_self_sqrt dx_pos.le,intervalIntegral.integral_sub
      ((I _).intervalIntegrable _ _) ((I _).intervalIntegrable _ _)]
  change (localInt (fun x ↦ G (x-edge j)) i -
    localInt (fun x ↦ G (x-edge (j.val+1))) i)/dx = _
  rw [rowH,rowH,compressed,show edge i - edge j = lag i j by unfold edge lag; ring,
    show edge i - edge (j.val+1) = lag i j-dx by unfold edge lag; push_cast; ring,
    show edge (i.val+1) - edge j = lag i j+dx by unfold edge lag; push_cast; ring,
    show edge (i.val+1) - edge (j.val+1) = lag i j by unfold edge lag; push_cast; ring]
  ring

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.cells
