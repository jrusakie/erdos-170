module

public import Ruler170.FormAction

/-!
# Rank two term in the projected operator

The 1/4 factor enters once in the diagonal estimate and twice
in the bound on the coupling to the omitted part.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Action

def identity : Action := ⟨id,fun h ↦ h.signal,fun _ _ ↦ Shares.symm _ _⟩

def add (T U : Action) : Action where
  act f := T.act f + U.act f
  map a := Shares.plus (T.map a) (U.map a)
  swap a b := by
    rw [dot_add a.signal (T.map b) (U.map b),dot_add b.signal (T.map a) (U.map a),
      T.swap a b,U.swap a b]

def scaled (t : ℝ) (U : Action) : Action where
  act f := t • U.act f
  map a := Shares.scaled t (U.map a)
  swap a b := by rw [dot_mul,dot_mul,U.swap a b]

def ray (f : ℝ → ℝ) (a : Signal f) : Action where
  act g := dot f g • f
  map _ := Shares.scaled _ a
  swap := by
    intro g h _ _
    rw [dot_mul,dot_mul,symm g f,symm h f,mul_comm]

end Action

def remove (A : Axes) := (Action.ray _ A.one).add ((Action.ray _ A.two).scaled 0.25)

def small (A : Axes) : Prop :=
  rest A.u + rest A.v/4 ≤ 0.000003 ∧ rest A.u + rest A.v/16 ≤ 0.00120^2

variable {f g : ℝ → ℝ} (A : Axes)

theorem projection (a : Signal g) :
    dot g ((remove A).act f) = dot A.u f * dot g A.u + 0.25 * dot A.v f * dot g A.v := by
  change dot g (dot A.u f • A.u + (0.25:ℝ) • (dot A.v f • A.v)) = _
  rw [dot_add a (scaled _ A.one) (scaled _ (scaled _ A.two)),dot_mul,dot_mul,dot_mul]
  ring

theorem diagonal (h : small A) (a : Signal g) (e : perpendicular g) :
    (remove A).form g ≤ 0.000003 * Spectral.weight g := by
  rw [Action.form,projection A a,symm A.u g,symm A.v g]
  linarith only [reduced A.one a e,reduced A.two a e,
    mul_le_mul_of_nonneg_right h.1 (nonnegative g)]

theorem crossing (h : small A) (a : Signal f) (b : Signal g) (e : perpendicular g) :
    dot g ((remove A).act f) ^ 2 ≤ 0.00120^2 * (Spectral.weight f * Spectral.weight g) := by
  have E := nonnegative (A.away f)
  rw [A.energy a] at E
  have U : dot A.u f ^ 2 + dot A.v f ^ 2 ≤ Spectral.weight f := by linarith only [E]
  have V : dot g A.u ^ 2 + (0.25 * dot g A.v)^2 ≤ 0.00120^2 * Spectral.weight g := by
    linarith only [reduced A.one b e,reduced A.two b e,
      mul_le_mul_of_nonneg_right h.2 (nonnegative g)]
  rw [projection _ b,show 0.25 * dot A.v f * dot g A.v = dot A.v f * (0.25 * dot g A.v) by ring]
  refine two_square.trans ?_
  exact (mul_le_mul U V (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (nonnegative _)).trans_eq (by ring)

end Ruler170.Forms
#print axioms Ruler170.Forms.crossing
