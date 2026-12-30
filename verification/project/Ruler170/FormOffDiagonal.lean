module

public import Ruler170.FormBlocks

/-!
# Coupling the step function and its orthogonal complement

The split with weights 1/5 and 4/5 is made before division by any
possible spectral gap. In particular no positive lower bound on
the omitted energy is needed.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable {A : Axes} {B C : Action} {D : Form} {a d : ℝ} {f g : ℝ → ℝ}

theorem mixed_B (p : Toeplitz B D) (a : ℝ) (x : Cell → ℝ)
    (q : Signal g) (e : perpendicular g) :
    (a * dot g (B.act (step x))) ^ 2 ≤ Spectral.weight g * (a^2 * Gram.value D x) := by
  rw [mul_pow,mul_left_comm (Spectral.weight g)]
  exact mul_le_mul_of_nonneg_left ((B.omitted (step_frame x) q e).trans
    (mul_le_mul_of_nonneg_left (p x) (nonnegative _))) (sq_nonneg _)

theorem weighted {x y E : ℝ} {u : Cell → ℝ} (p : x^2 ≤ E * (a^2 * Gram.value D u))
    (q : y^2 ≤ Gram.edge^2 * (Gram.norm2 u * E)) :
    (x+y)^2 ≤ E * Gram.coupling D a u := by
  unfold Gram.coupling
  linarith only [p,q,sq_nonneg (4*x-y)]

theorem off (u : small A) (p : Toeplitz B D) (c : C.Bound 0.00243) (a d : ℝ)
    (x : Cell → ℝ) (q : Signal g) (e : perpendicular g) :
    dot g ((combined A B C a d).act (step x)) ^ 2 ≤
      Spectral.weight g * Gram.coupling D a x := by
  rw [expand A B C a d (step_frame x) q,e x,mul_zero,zero_add]
  have E := compact A C u c (step_frame x) q e
  rw [step_weight] at E
  exact weighted (mixed_B p a x q e) E

def scalar (P : Grid) (a : ℝ) := P.g a + Gram.margin + 0.00243 + 0.000003

theorem lower_estimate {P : Grid} {r : ℝ} {c : Recipe}
    (u : small A) (t : Toeplitz B P.D) (b : Positive B) (h : C.Bound 0.00243)
    (a0 : 0 ≤ a) (q : Frame f)
    (m : P.M a r = (combined A B C a (scalar P a)).entry)
    (l : (combined A B C a (scalar P a)).form f - 1e-10*Spectral.weight f ≤ c.value a r f) :
    P.lower a r f ≤ c.value a r f := by
  have K := off u t h a (scalar P a) (coeff f) (omit_signal q.signal) (omit_perp q.signal)
  rw [omit_weight q.signal,← low] at K
  have L := sqrt_le_sqrt K
  rw [sqrt_sq_eq_abs] at L
  have E := (abs_le.mp L).1
  have H := diag A B C a (scalar P a) u b h a0 (omit_frame q) (omit_perp q.signal)
  rw [omit_weight q.signal,
    show scalar P a - 0.00243 - 0.000003 = P.g a + Gram.margin by unfold scalar; ring] at H
  rw [Action.split _ q] at l
  rw [Grid.lower,m]
  linarith only [l,E,H]

end Ruler170.Forms
#print axioms Ruler170.Forms.lower_estimate
