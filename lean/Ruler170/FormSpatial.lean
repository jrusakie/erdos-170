module

public import Ruler170.FormPair

/-!
# Exact spatial form at a vertex

The coefficient r is the vertex parameter. It does not have to
agree with the deviation of the actual cluster.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Recipe
variable {c : Recipe}

structure Regular (c : Recipe) : Prop where
  primal : Good c.h
  response : Good c.p
  first : Good c.W
  second : Good c.Y

namespace Regular
variable (h : c.Regular)

def base :=
  (((diffBlock c.b ⟨c.W,h.first⟩).scale (-1/2)).add
    ((diffBlock c.b (fixed 1)).scale (1/(2*c.m)))).add
      (lineBlock c.b ⟨c.h,h.primal⟩)

def direction :=
  (lineBlock c.b ⟨c.p,h.response⟩).add (diffBlock c.b ⟨c.Y,h.second⟩)

def raw (a r : ℝ) :=
  (h.base.add (h.direction.scale r)).add ((strip c.b).scale (1/(2*a)))

def spatial (a r : ℝ) := (h.raw a r).sym

variable {f : ℝ → ℝ} (t : Frame f)

include t

theorem base_value : h.base.value f = c.low f := by
  rw [base,Array2.add_value _ _ t.signal,Array2.add_value _ _ t.signal,
    Array2.scale_value,Array2.scale_value,diff_eval _ _ t,diff_eval _ _ t,sum_eval _ _ t]
  change -1/2 * differenceForm c.b c.W f + 1/(2*c.m) * differenceForm c.b (fun _ ↦ 1) f +
    lineForm c.b c.h f = _
  unfold low
  ring

theorem direction_value : h.direction.value f = c.high f := by
  rw [direction,Array2.add_value _ _ t.signal,sum_eval _ _ t,diff_eval _ _ t]
  rfl

theorem spatial_value (a r : ℝ) :
    (h.spatial a r).operator.form f = c.low f + r*c.high f + paired c.b f/(2*a) := by
  rw [spatial,Array2.remove_sym _ t,raw,Array2.add_value _ _ t.signal,
    Array2.add_value _ _ t.signal,Array2.scale_value,Array2.scale_value,
    h.base_value t,h.direction_value t,directed_pair t.signal]
  ring

end Regular
end Recipe

theorem regular (s : Setting) (w : Corners s) (A : Axes) : (recipe s w A).Regular :=
  ⟨⟨s.sol.1.piece.meas,s.sol.1.piece.bdd⟩,⟨s.slope.piece.meas,s.slope.piece.bdd⟩,good w.W,good w.Y⟩

def diagonalTerm (a : ℝ) := a*κ - radius/(2*a) - 0.041

theorem remove_form (A : Axes) {f : ℝ → ℝ} (t : Signal f) :
    (remove A).form f = dot A.u f ^ 2 + 0.25*dot A.v f ^ 2 := by
  rw [Action.form,projection A t,symm f A.u,symm f A.v]
  ring

theorem exact_form {c : Recipe} (h : c.Regular) {f : ℝ → ℝ} (t : Frame f) (a r : ℝ) :
    c.value a r f = diagonalTerm a * Spectral.weight f + a * kernelB.operator.form f +
      ((h.spatial a r).operator.form f - (remove c.axes).form f) := by
  rw [h.spatial_value t,energy t,remove_form c.axes t.signal,
    Recipe.value,Recipe.reserved,expression,diagonalTerm]
  ring

end Ruler170.Forms
#print axioms Ruler170.Forms.exact_form
