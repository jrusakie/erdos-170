module

public import Ruler170.TraceAffine

/-!
# Entry formula for the spatial kernel
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

namespace Plan
variable (A : Plan)

def diag (r : ℝ) (i j : Cell) :=
  exp (-2*(level i j-2*b₀)) *
    (tap hyper (even A.V) (Band.lag i j) + r*tap hyper (even A.Y) (Band.lag i j))

def anti (r : ℝ) (i j : Cell) :=
  cosh (2*Band.lag i j) *
    (tap hyper A.H.val (level i j) + r*tap hyper A.P.val (level i j))

theorem main_diag (r : ℝ) (i j : Cell) : rect i j (A.row r) = A.diag r i j := by
  rw [rect_formula]
  unfold row
  rw [difference (A.diff_good r)
    (show Continuous (fun t ↦ exp (-2*(t-2*b₀))) by fun_prop) (weight_exp (2*b₀)),shift]
  unfold diag level
  rw [← tap_affine (even_good _) (even_good _)]
  rfl

theorem anti_diag (r : ℝ) (i j : Cell) : rect i j (A.column r) = A.anti r i j := by
  rw [rect_formula]
  unfold column
  rw [sum (A.line_good r)
    (show Continuous (fun t ↦ cosh (2*t)) by fun_prop) weight_cosh,shift]
  unfold anti level
  rw [← tap_affine (good _) (good _)]
  rfl

theorem spatial (a r : ℝ) (i j : Cell) :
    (A.kernel a r).operator.entry i j = A.diag r i j + A.anti r i j + 1/(2*a)*E i j := by
  rw [rect_entry,rect_eq (G := A.raw a r) i j (fun _ p _ q ↦ A.val a r p q)]
  unfold raw
  rw [rect_add ((A.row_finite r).add (A.column_finite r)) (pair_int.scale _),
    rect_add (A.row_finite r) (A.column_finite r),A.main_diag,A.anti_diag,
    rect_scale,← rect_entry,pair_cell]

end Plan
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Plan.spatial
