module

public import Ruler170.JetFormPair
public import Ruler170.JetFormTriple

/-!
# The scalar test on the fixed trial functions

Keep the integer margin above the threshold 2.301765 separately.
The inequality here concerns the trial form only.
-/

@[expose] public section
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Stationary

theorem form_integer :
    formUpper formPairRows formTripleRows ≤ -(2301765*10^264) - 10^262 := by
  decide +kernel

theorem form_weight : 2.301 ≤ -form dual.val slope.val :=
  weight_bridge formPairRows_ok formTripleRows_ok
    (form_integer.trans (by decide +kernel))

end Ruler170.Jets
#print axioms Ruler170.Jets.form_integer
#print axioms Ruler170.Jets.form_weight
