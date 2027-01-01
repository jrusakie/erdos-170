import Ruler170.Reduction
open MeasureTheory
section
variable {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
variable (width : 1-2*b < 2*a^2)
include p width in
example : SparseRulers.Feasible (Ruler170.Profile.measure a h) :=
  p.feasible width
end
example {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h) :
    SparseRulers.Feasible (Ruler170.Profile.measure a h) :=
  p.feasible
