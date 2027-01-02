module

public import Ruler170.TraceSpatial

/-!
# The assembled real grid including both rank corrections

All of the unrounded entries are fixed before the choice of any
competing measure or any smoothing profiles.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def kr (i j : Cell) : ℝ := if i = j then 1 else 0

theorem unit_pair (i j : Cell) : dot (unit i) (unit j) = kr i j := by
  have E : Forms.step (kr i) = unit i := by
    simp [Forms.step,kr,ite_smul]
  rw [coefficient,← E,step_coeff]

def gap (a : ℝ) := diagonalTerm a - Gram.margin - 0.00243 - 0.000003

namespace Plan
variable (A : Plan)

def rank (i j : Cell) :=
  coeff A.axes.u i * coeff A.axes.u j + (coeff A.axes.v i / 2)*(coeff A.axes.v j / 2)

def matrix (a r : ℝ) (i j : Cell) :=
  diagonalTerm a * kr i j + a*Band.compressed i j + E i j/(2*a) +
    A.diag r i j + A.anti r i j - A.rank i j

def grid : Grid := ⟨E,Band.D,A.matrix,gap⟩
def model : Model := ⟨A.axes,pairKernel b₀,A.kernel⟩

theorem rank_eq (i j : Cell) :
    dot (unit i) ((remove A.axes).act (unit j)) = A.rank i j := by
  rw [projection _ (unit_frame i).signal,Shares.symm (unit i) A.axes.u,
    Shares.symm (unit i) A.axes.v,coefficient,coefficient,coefficient,coefficient,rank]
  ring

theorem assembled (a r : ℝ) : A.grid.M a r = (A.model.vertex a r).entry := by
  funext i j
  change A.matrix a r i j =
    dot (unit i) ((combined A.axes kernelB.operator (A.kernel a r).operator a
      (diagonalTerm a)).act (unit j))
  rw [expand _ _ _ _ _ (unit_frame j) (unit_frame i).signal,A.rank_eq,unit_pair]
  change A.matrix a r i j = diagonalTerm a*kr i j + a * kernelB.operator.entry i j +
    ((A.kernel a r).operator.entry i j - A.rank i j)
  rw [Band.cells,A.spatial,matrix]
  ring

theorem shift_eq (a : ℝ) : scalar A.grid a = diagonalTerm a := by
  unfold Forms.scalar grid gap
  dsimp only
  ring

end Plan
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Plan.assembled
