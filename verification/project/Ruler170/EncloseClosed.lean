module

public import Ruler170.EncloseData

/-!
# Fixed data tests with no assumed input inequalities
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

def rightK : ℕ := 160297*10^39
def tipK : ℕ := knot+10^39

theorem hbox : forward.check knot B ⟨-1600000,1600000⟩ 1 = true := by decide +kernel
theorem hcut : forward.check knot rightK ⟨-307,307⟩ 3 = true := by decide +kernel
theorem htip : forward.check knot tipK ⟨-4,4⟩ 2 = true := by decide +kernel
theorem vbox : dual.check knot B ⟨160000,1300000⟩ 3 = true := by decide +kernel
theorem pbox : slope.check knot B ⟨-5283000,5283000⟩ 9 = true := by decide +kernel
theorem pcut : slope.check knot rightK ⟨5280000,5283000⟩ 0 = true := by decide +kernel

end Ruler170.Enclose
#print axioms Ruler170.Enclose.pbox
