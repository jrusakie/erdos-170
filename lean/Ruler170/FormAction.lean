module

public import Ruler170.FormCauchy

/-!
# Symmetric compressed forms

Only symmetry under the integral and a signal bound are needed.
They imply the splitting identity and determine the form on the
whole step space from its entries on individual normalized cells.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Action where
  act : (ℝ → ℝ) → (ℝ → ℝ)
  map : ∀ {f}, Frame f → Signal (act f)
  swap : ∀ {f g}, Frame f → Frame g → dot f (act g) = dot g (act f)

namespace Action
variable (T : Action) {f g : ℝ → ℝ}

def entry (i j : Cell) := dot (unit i) (T.act (unit j))
def form (f : ℝ → ℝ) := dot f (T.act f)

theorem entry_swap (i j : Cell) : T.entry i j = T.entry j i :=
  T.swap (unit_frame i) (unit_frame j)

theorem step_form (x : Cell → ℝ) : T.form (step x) = Gram.value T.entry x := by
  have E (i : Cell) : dot (T.act (step x)) (unit i) = ∑ j, T.entry i j * x j := by
    rw [symm,T.swap (unit_frame i) (step_frame x),symm,against_step _ (T.map (unit_frame i))]
    apply Finset.sum_congr rfl
    intro j _
    rw [← coefficient,symm,← T.swap (unit_frame i) (unit_frame j),mul_comm]
    rfl
  rw [form,symm,against_step _ (T.map (step_frame x))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← coefficient,E,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem addition (a : Frame f) (b : Frame g) :
    T.form (f+g) = T.form f + 2 * dot g (T.act f) + T.form g := by
  have E (X : ℝ → ℝ) (s : Signal X) :
      dot (f+g) X = dot f X + dot g X := by
    rw [symm,dot_add s a.signal b.signal,symm X f,symm X g]
  rw [form,E _ (T.map (a.add b)),T.swap a (a.add b),T.swap b (a.add b),
    E _ (T.map a),E _ (T.map b),T.swap a b]
  unfold form
  ring

theorem split (a : Frame f) :
    T.form f = Gram.value T.entry (coeff f) + 2 * dot (omitPart f) (T.act (low f)) +
      T.form (omitPart f) := by
  have E := T.addition (low_frame f) (omit_frame a)
  rw [show low f + omitPart f = f by unfold omitPart; abel] at E
  exact E.trans (by rw [← T.step_form]; rfl)

theorem omitted (a : Frame f) (b : Signal g) (e : perpendicular g) :
    dot g (T.act f) ^ 2 ≤ Spectral.weight g * rest (T.act f) := reduced (T.map a) b e

end Action
end Ruler170.Forms
#print axioms Ruler170.Forms.Action.split
