module

public import Ruler170.FormDirections

/-!
# From the norm of the omitted part to the two scalar estimates

The high term is quadratic in the omitted vector. The mixed term
uses the two energies separately.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Action
variable (T : Action) {f g : ℝ → ℝ} {β : ℝ}

def Bound (β : ℝ) : Prop := ∀ f, Frame f → rest (T.act f) ≤ β^2 * Spectral.weight f

theorem mixed (h : T.Bound β) (a : Frame f) (b : Signal g) (e : perpendicular g) :
    dot g (T.act f) ^ 2 ≤ β^2 * (Spectral.weight f * Spectral.weight g) :=
  (T.omitted a b e).trans ((mul_le_mul_of_nonneg_left (h _ a) (nonnegative g)).trans_eq (by ring))

theorem diagonal (h : T.Bound β) (p : 0 ≤ β) (a : Frame f) (e : perpendicular f) :
    |T.form f| ≤ β * Spectral.weight f := by
  apply le_of_sq_le_sq _ (mul_nonneg p (nonnegative _))
  rw [sq_abs,mul_pow,show Spectral.weight f ^ 2 = Spectral.weight f * Spectral.weight f from sq _]
  exact T.mixed h a a.signal e

theorem parts (h : T.Bound 0.00043) (a : Frame f) :
    0 ≤ rest f ∧
    dot (omitPart f) (T.act (low f)) ^ 2 ≤ 0.00043^2 * Gram.norm2 (coeff f) * rest f ∧
    T.form (omitPart f) ≤ 0.00043 * rest f := by
  have E := T.mixed h (low_frame f) (omit_signal a.signal) (omit_perp a.signal)
  rw [low_weight,omit_weight a.signal,← mul_assoc] at E
  have A := (abs_le.mp (T.diagonal h (by norm_num) (omit_frame a) (omit_perp a.signal))).2
  rw [omit_weight a.signal] at A
  exact ⟨a.signal.regular.bessel,E,A⟩

theorem upper {P : Grid} {v : ℝ} (h : T.Bound 0.00043) (m : P.E = T.entry)
    (a : Frame f) (b : paired v f ≤ T.form f + 1e-10*Spectral.weight f) :
    paired v f ≤ P.upper f := by
  obtain ⟨_,i,j⟩ := T.parts h a
  have k := sqrt_le_sqrt i
  rw [sqrt_sq_eq_abs] at k
  have K := (le_abs_self _).trans k
  rw [Grid.upper,m]
  rw [T.split a] at b
  linarith only [b,K,j]

end Action
end Ruler170.Forms
#print axioms Ruler170.Forms.Action.upper
