module

public import Ruler170.EncloseMimic

/-!
# Closed comparison on the whole curved part
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem matches_all : input.all test = true := by decide +kernel

theorem last_box : forward.check (B-knot) B ⟨1595912,1595913⟩ 0 = true := by
  decide +kernel

end Ruler170.Enclose
#print axioms Ruler170.Enclose.matches_all
