module

public import Ruler170.TraceBoundary

/-!
# A fixed model of the five matrices

The four profiles are read in the normalisation of the diagonal
arrays. In particular V and Y already include the divisor 2ℓ₀.
Use the absolute lag for them and the sum of the abscissae for H
and P.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

structure Plan where
  axes : Axes
  V : Test
  Y : Test
  H : Test
  P : Test

namespace Plan
variable (A : Plan)

def diff (r s : ℝ) := A.V.val |s| + r * A.Y.val |s|
def line (r z : ℝ) := A.H.val z + r * A.P.val z

theorem diff_good (r : ℝ) : Good (A.diff r) :=
  ((good A.V).comp measurable_abs).add (((good A.Y).comp measurable_abs).smul r)

theorem line_good (r : ℝ) : Good (A.line r) :=
  (good A.H).add ((good A.P).smul r)

def row (r x y : ℝ) := A.diff r (x-y) * exp (-2*(x+y-2*b₀))
def column (r x y : ℝ) := A.line r (x+y) * cosh (2*(x-y))

def raw (a r x y : ℝ) :=
  (A.row r x y + A.column r x y) + 1/(2*a)*(pairKernel b₀).val x y

theorem row_finite (r : ℝ) : Finite (A.row r) :=
  finite (A.diff_good r) (measurable_fst.sub measurable_snd)
    (b := fun z ↦ exp (-2*(z.1+z.2-2*b₀))) (by fun_prop)

theorem column_finite (r : ℝ) : Finite (A.column r) :=
  finite (A.line_good r) (measurable_fst.add measurable_snd)
    (b := fun z ↦ cosh (2*(z.1-z.2))) (by fun_prop)

theorem symm (a r x y : ℝ) : A.raw a r y x = A.raw a r x y := by
  simp only [raw,row,column,diff,add_comm y x,← neg_sub x y,abs_neg,mul_neg,cosh_neg,
    (pairKernel b₀).even y x]

end Plan
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Plan.symm
