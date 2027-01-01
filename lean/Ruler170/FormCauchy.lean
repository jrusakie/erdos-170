module

public import Ruler170.FormCells

/-!
# Estimates in the part omitted by projection

All products use ordinary integrals. The zero-energy case is
included to permit a zero profile or an exact step function.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable {f g : ℝ → ℝ}

theorem nonnegative (f : ℝ → ℝ) : 0 ≤ Spectral.weight f :=
  (dot_nonneg _).trans_eq (square f)

theorem scalar_sq {a b d : ℝ} (p : 0 ≤ a) (h : ∀ t : ℝ, 0 ≤ a*t^2 - 2*d*t + b) :
    d^2 ≤ a*b := by
  rcases p.eq_or_lt with l | l
  · rw [← l,zero_mul]
    by_cases e : d = 0
    · simp [e]
    have H := h ((b+1)/(2*d))
    rw [← l,zero_mul,mul_div_cancel₀ _ (by positivity)] at H
    linarith only [H]
  have H := h (d/a)
  field_simp at H
  linarith only [H]

theorem schwarz (a : Signal f) (b : Signal g) :
    dot f g ^ 2 ≤ Spectral.weight f * Spectral.weight g := by
  apply scalar_sq (nonnegative f)
  intro t
  have E := dot_nonneg (g - t • f)
  have e := b.sub (scaled t a)
  rw [dot_sub e b (scaled t a),dot_mul,symm _ g,symm _ f,dot_sub b b (scaled t a),
    dot_sub a b (scaled t a),dot_mul,dot_mul,square,square,symm g] at E
  linarith only [E]

def perpendicular (g : ℝ → ℝ) : Prop := ∀ x, dot g (step x) = 0

theorem omit_perp (b : Signal g) : perpendicular (omitPart g) := fun x ↦ orthogonal x b

theorem reduced (a : Signal f) (b : Signal g) (e : perpendicular g) :
    dot g f ^ 2 ≤ Spectral.weight g * rest f := by
  have E := schwarz b (omit_signal a)
  rw [omit_weight a,omitPart,dot_sub b a (low_frame f).signal,low,e (coeff f),sub_zero] at E
  exact E

theorem two_square {u v x y : ℝ} :
    (u*x+v*y)^2 ≤ (u^2+v^2)*(x^2+y^2) := by
  linarith only [sq_nonneg (u*y - v*x)]

theorem add_bounds {x y a b r : ℝ} (l : 0 ≤ a) (h : 0 ≤ b) (p : 0 ≤ r)
    (e : x^2 ≤ a^2*r) (f : y^2 ≤ b^2*r) : (x+y)^2 ≤ (a+b)^2*r := by
  have t : |x| ≤ a * √r := by
    apply le_of_sq_le_sq _ (mul_nonneg l (sqrt_nonneg _))
    rwa [sq_abs,mul_pow,sq_sqrt p]
  have u : |y| ≤ b * √r := by
    apply le_of_sq_le_sq _ (mul_nonneg h (sqrt_nonneg _))
    rwa [sq_abs,mul_pow,sq_sqrt p]
  have z := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans (add_le_add t u)) 2
  rwa [sq_abs,← add_mul,mul_pow,sq_sqrt p] at z

end Ruler170.Forms
#print axioms Ruler170.Forms.reduced
