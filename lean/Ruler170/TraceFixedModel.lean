module

public import Ruler170.TraceReference

/-!
# Transport of the fixed reference to the exact recipe

The approximation of the response is needed only outside the two thin
boundary strips. The primary kernel uses the even extension of W, but
only one copy of the one-sided response on a positive argument.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Wirtinger Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Shares

variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)
    (P : Variation a b h p) {Y Z : Test} (u : ResponseBounds b Y)
    (z : ResponseTable Y Z) (A : Axes)
include S P u z

theorem fixed_errors {r : ℝ} (e : |r| ≤ 0.01) :
    Errors (referencePlan A Z) ((S.fixedSource A Y Z).atRecipe a b h p) r := by
  refine ⟨?_,?_,fun _ ht ↦ S.fixed_secondary P A Y Z e ht⟩
  · intro t ht
    rw [S.fixed_primary u A Z p r ht,reference_diff A Z r ht.1]
    have w₁ := S.w_box t
    have ws : |w t| ≤ 1.35 := by rw [abs_of_nonneg w₁.1]; exact w₁.2
    exact ⟨ref_size S.mass_unit ws e ((u.unit ht.2).trans (by norm_num)),
      ref_size (by norm_num [centre]) ((v_height t).trans (by norm_num)) e (z.size t ht)⟩
  intro t ht k
  rw [S.fixed_primary u A Z p r ht,reference_diff A Z r ht.1]
  exact ref_error S.mass_reciprocal (S.outside_w ht.2 k) e (z.close t ht k)

theorem fixed_precision :
    (referencePlan A Z).Precision ((S.fixedSource A Y Z).atRecipe a b h p) := by
  refine ⟨axes_self A,fun r m ↦ S.fixed_errors P u z A ?_⟩
  rcases (show r = -0.0048 ∨ r = 0.0071 from m) with l | l <;> rw [l] <;> norm_num

omit P in
theorem fixed_model : (S.fixedSource A Y Z).FixedModel := by
  obtain ⟨p,V⟩ := (verified_residuals.narrow.toTables.variation S.1).exists
  exact S.fixedModel_of_fit V u (referencePlan A Z) A (S.fixed_precision V u z A)

omit P z in
theorem exact_model : (S.fixedSource A Y Y).FixedModel :=
  S.fixed_model u u.exact_table A

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @fixed_precision
#check @fixed_model
#check @exact_model
#print axioms fixed_precision
#print axioms fixed_model
#print axioms exact_model
