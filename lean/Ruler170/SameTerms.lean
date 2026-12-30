module

public import Ruler170.Regroup
public import Ruler170.Expansion

/-!
# Common truncations of the two series

Even if the individual signed digits differ, the two sums agree
exactly on each interval selected by the rule of thirds.
-/

@[expose] public section
open Finset
noncomputable section

namespace Ruler170.Regroup
open Stationary Stationary.Series
variable {H V P : ℝ → ℝ} (trial : Narrow H V P)
include trial

theorem same (A : ℕ → ℝ) (ha : ∀ n, |A n-number| < (1/2:ℝ)^n) :
    (∀ i, integer A i = code H (place A i)) ∧
    ∀ i, block A i = ∑ n ∈ Ico (place A i) (place A (i+1)), summand H n := by
  have E := select A ha (code H) trial.start_code (fun j =>
    (trial.rounded j).le.trans (by norm_num))
  refine ⟨E,over_interval A ?_⟩
  intro i
  rw [trial.digits,point,E]

end Ruler170.Regroup
#print axioms Ruler170.Regroup.same
