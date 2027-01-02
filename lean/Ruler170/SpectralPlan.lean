module

public import Ruler170.CellProjection

/-! # Five tests independent of all competitors -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral

abbrev Form := Cell → Cell → ℝ

structure Grid where
  E : Form
  D : Form
  M : ℝ → ℝ → Form
  g : ℝ → ℝ

namespace Grid
variable (G : Grid)

structure Valid : Prop where
  positive : ∀ x, 0 ≤ Gram.value G.D x
  one : Gram.Test (Gram.pairCheck G.E)
  four : ∀ a ∈ ({0.6219,0.6303} : Set ℝ), ∀ r ∈ ({-0.0048,0.0071} : Set ℝ),
    0 < G.g a ∧ Gram.Test (Gram.schur (G.M a r) G.D a (G.g a))

def upper (f : ℝ → ℝ) :=
  Gram.value G.E (coeff f) + 2*√(0.00043^2 * Gram.norm2 (coeff f)*rest f)
    + 0.00043*rest f + 1e-10*weight f

def lower (a r : ℝ) (f : ℝ → ℝ) :=
  Gram.value (G.M a r) (coeff f) - 2*√(rest f * Gram.coupling G.D a (coeff f))
    + (G.g a+Gram.margin)*rest f - 1e-10*weight f

variable {G} {f : ℝ → ℝ}

theorem split (f : ℝ → ℝ) : Gram.norm2 (coeff f) + rest f = weight f :=
  add_sub_cancel _ _

theorem Valid.pair_bound (v : G.Valid) (h : Regular f) :
    G.upper f ≤ 0.150900 * weight f := by
  rw [← split f]
  have p := mul_nonneg (mul_nonneg (sq_nonneg (0.00043:ℝ))
    (Gram.norm2_nonneg (coeff f))) h.bessel
  apply Gram.pair v.one h.bessel (sq_sqrt p).le le_rfl
  rw [upper,split]

theorem Valid.form_bound (v : G.Valid) (h : Regular f) (a : ℝ)
    (ha : a ∈ ({0.6219,0.6303} : Set ℝ)) (r : ℝ) (hr : r ∈ ({-0.0048,0.0071} : Set ℝ)) :
    0.00593 * weight f ≤ G.lower a r f := by
  rw [← split f]
  obtain ⟨p,m⟩ := v.four a ha r hr
  have n : 0 ≤ Gram.coupling G.D a (coeff f) := by
    have := v.positive (coeff f)
    have := Gram.norm2_nonneg (coeff f)
    unfold Gram.coupling
    positivity
  have cross := (neg_sq (√(rest f * Gram.coupling G.D a (coeff f)))).trans
    (sq_sqrt (mul_nonneg h.bessel n))
  apply Gram.compressed m p h.bessel n cross.le le_rfl
  rw [lower,split,mul_neg,← sub_eq_add_neg]

end Grid
end Ruler170.Spectral
#print axioms Ruler170.Spectral.Grid.Valid.pair_bound
#print axioms Ruler170.Spectral.Grid.Valid.form_bound
