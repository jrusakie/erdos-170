module

public import Ruler170.JetSeries

/-!
# Dropping the head is differentiation
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

theorem val_D (p : List ℤ) (i : ℕ) (x : ℝ) :
    HasDerivAt (val p (i+1)) (val p i x) x := by
  induction p generalizing i with
  | nil => simpa [val] using! hasDerivAt_const x (0:ℝ)
  | cons a t ih =>
    have H : HasDerivAt (fun y : ℝ ↦ (a:ℝ)*y^(i+1)/((i+1).factorial:ℝ))
        ((a:ℝ)*x^i/(i.factorial:ℝ)) x := by
      have P := (((hasDerivAt_id' x).pow (i+1)).const_mul (a:ℝ)).div_const
        ((i+1).factorial:ℝ)
      convert P using 1
      rw [Nat.factorial_succ,Nat.add_sub_cancel]
      have K : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
      push_cast
      field_simp
    have e : val (a::t) (i+1) =
        (fun y : ℝ ↦ (a:ℝ)*y^(i+1)/((i+1).factorial:ℝ)) + val t (i+1+1) := by
      funext y
      rw [val,Pi.add_apply]
    rw [e,val]
    exact H.add (ih (i+1))

theorem E_D (c : ℤ) (p : List ℤ) (x : ℝ) : HasDerivAt (E (c::p)) (E p x) x := by
  have H : E (c::p) = fun t ↦ (c:ℝ) + val p 1 t := by
    funext y
    simp [E,val]
  rw [H]
  exact (val_D p 0 x).const_add _

theorem E_cont (p : List ℤ) : Continuous (E p) := by
  cases p with
  | nil => exact continuous_const
  | cons a p => exact continuous_iff_continuousAt.mpr fun x ↦ (E_D a p x).continuousAt

theorem E_negD (p : List ℤ) (t x : ℝ) :
    HasDerivAt (fun y ↦ -E (0::p) (t-y)) (E p (t-x)) x := by
  have H := ((E_D 0 p (t-x)).comp x ((hasDerivAt_id' x).const_sub t)).neg
  simpa only [mul_neg_one,neg_neg] using! H

end

end Ruler170.Jets
#print axioms Ruler170.Jets.E_D
