module

public import Ruler170.FormTail

/-!
# Splitting the four operators into their blocks

The scalar multiple of the identity disappears from the mixed block.
The compact positive multiplier is kept in the diagonal estimate.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def combined (A : Axes) (B C : Action) (a d : ℝ) :=
  (((Action.identity.scaled d).add (B.scaled a)).add C).add ((remove A).scaled (-1))

def Positive (B : Action) : Prop := ∀ f, Frame f → 0 ≤ B.form f

def Toeplitz (B : Action) (D : Form) : Prop :=
  ∀ x, rest (B.act (step x)) ≤ Gram.value D x

theorem Toeplitz.nonneg {B : Action} {D : Form} (h : Toeplitz B D) (x : Cell → ℝ) :
    0 ≤ Gram.value D x :=
  (B.map (step_frame x)).regular.bessel.trans (h x)

variable (A : Axes) (B C : Action) (a d : ℝ) {f g : ℝ → ℝ}

theorem expand (p : Frame f) (q : Signal g) :
    dot g ((combined A B C a d).act f) =
    d*dot g f + a*dot g (B.act f) + (dot g (C.act f) - dot g ((remove A).act f)) := by
  let L := Action.identity.scaled d
  let R := B.scaled a
  change dot g (((L.add R).add C).act f + ((remove A).scaled (-1)).act f) = _
  rw [dot_add q (((L.add R).add C).map p) (((remove A).scaled (-1)).map p)]
  change dot g ((L.add R).act f + C.act f) + dot g ((-1:ℝ) • (remove A).act f) = _
  rw [dot_add q ((L.add R).map p) (C.map p),dot_mul]
  change dot g (d • f + a • B.act f) + _ + _ = _
  rw [dot_add q (scaled _ p.signal) (scaled _ (B.map p)),dot_mul,dot_mul]
  ring

theorem diag (h : small A) (b : Positive B) (c : C.Bound 0.00243) (u : 0 ≤ a)
    (q : Frame g) (e : perpendicular g) :
    (d-0.00243-0.000003)*Spectral.weight g ≤ (combined A B C a d).form g := by
  have E := (abs_le.mp (C.diagonal c (by norm_num) q e)).1
  have F := diagonal A h q.signal e
  have G := mul_nonneg u (b g q)
  unfold Action.form at E F G ⊢
  rw [expand A B C a d q q.signal,square]
  linarith only [E,F,G]

theorem compact (h : small A) (c : C.Bound 0.00243) (p : Frame f)
    (q : Signal g) (e : perpendicular g) :
    (dot g (C.act f) - dot g ((remove A).act f)) ^ 2 ≤
      Gram.edge^2 * (Spectral.weight f * Spectral.weight g) := by
  rw [sub_eq_add_neg,Gram.edge]
  exact add_bounds (by norm_num) (by norm_num) (mul_nonneg (nonnegative _) (nonnegative _))
    (C.mixed c p q e) ((neg_sq _).trans_le (crossing A h p.signal q e))

end Ruler170.Forms
#print axioms Ruler170.Forms.diag
