module

public import Ruler170.Pairing

/-!
# Resolving the sign of the central defect

A trial tangent is more accurate for this scalar than an approximation of
the adjoint. Testing the exact adjoint against that tangent reduces the
error to the residual in the primal linear equation.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

variable {a s r b : ℝ} {w f g v p : ℝ → ℝ}

theorem Piece.corr_flip (_hf : Piece s f) (_hg : Piece r g) (t : ℝ) :
    corr f g t = corr g f (-t) := by
  unfold corr
  rw [← integral_add_right_eq_self (fun x ↦ g x * f (x + -t)) t]
  simp only [add_neg_cancel_right, mul_comm]

theorem Piece.corr_left (hf : Piece s f) (hg : Piece r g)
    {K : ℝ} (hk : ∀ t, |f t| ≤ K) (t : ℝ) : |corr f g t| ≤ size g*K := by
  rw [hf.corr_flip hg]
  exact hf.corr_size hk hg.integrable _

theorem Piece.pair_bound (hw : Piece s w) (hf : ∀ t ∈ Icc s 1, |f t| ≤ r)
    (_hr : 0 ≤ r) : |pair w f| ≤ size w * r := by
  unfold pair size
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hw.integrable.abs.mul_const r)
    (Eventually.of_forall fun x ↦ ?_)).trans
  · rw [integral_mul_const]
  · rw [Real.norm_eq_abs,abs_mul]
    by_cases hx : x ∈ Icc s 1
    · exact mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg _)
    · rw [hw.off x hx,abs_zero,zero_mul,zero_mul]

/-- Difference of two linearizations, tested on the same direction. -/
theorem linear_change {a' : ℝ} (hf : Piece s f) (hg : Piece s g) (hp : Piece s p)
    {A B C D : ℝ} (ha : |a-a'| ≤ A) (hb : ∀ t, |f t - g t| ≤ B)
    (hc : ∀ t, |p t| ≤ C) (hd : size p ≤ D) (t : ℝ) :
    |linear a f p t - linear a' g p t| ≤ A*C + 2*D*B := by
  have E : linear a f p t - linear a' g p t =
      (a-a')*p t + corr (f-g) p t + corr p (f-g) t := by
    unfold linear
    rw [hf.corr_sub_left hg hp,hp.corr_sub_right hf hg]
    ring
  have hn := (abs_nonneg _).trans (hb 0)
  have x : |(a-a')*p t| ≤ A*C := by
    rw [abs_mul]
    exact mul_le_mul ha (hc t) (abs_nonneg _) ((abs_nonneg _).trans ha)
  have y := ((hf.sub hg).corr_left hp hb t).trans (mul_le_mul_of_nonneg_right hd hn)
  have z := ((hf.sub hg).corr_size hb hp.integrable t).trans (mul_le_mul_of_nonneg_right hd hn)
  rw [E]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add x y)) z).trans_eq (by ring))

/-- The extra scalar is an exact integral of the trial coefficients. -/
structure Tangent (g p : ℝ → ℝ) : Prop where
  piece : Piece b₀ p
  height : ∀ t, |p t| ≤ 5.3
  area : size p ≤ 2.43
  residual : ∀ t ∈ Icc b₀ 1, |linear a₀ g p t + g t| ≤ 2.63e-43
  integral : |1 + (∫ t, p t) + 7.02333e-40| ≤ 1e-45

theorem Central.defect_bound (data : Central g) (test : Tangent g p)
    (cand : Candidate a b₀ f) (d : Adjoint a b₀ f w) (hw : ∀ t, |w t| ≤ 1.35) :
    -7.06e-40 ≤ defect f w ∧ defect f w ≤ -6.99e-40 := by
  obtain ⟨ha,hf,_⟩ := data.error cand
  have diff := linear_change cand.piece data.fine.base test.piece ha hf test.height test.area
  have R (t : ℝ) (ht : t ∈ Icc b₀ 1) : |(linear a f p + f) t| ≤ 2.33e-42 := by
    rw [Pi.add_apply,abs_le]
    have L := abs_le.mp (diff t)
    have H := abs_le.mp (test.residual t ht)
    have C := abs_le.mp (hf t)
    constructor <;> linarith only [L,H,C]
  have e := d.piece.pair_bound R (by norm_num)
  rw [pair_add (d.piece.linear_int cand.piece test.piece a) (d.piece.pair_int cand.integrable),
      d.test cand.piece test.piece] at e
  have E := abs_le.mp e
  have W := d.piece.size_le centre_mem (by norm_num) hw
  have P := abs_le.mp test.integral
  change -7.06e-40 ≤ 1 - pair w f ∧ 1 - pair w f ≤ -6.99e-40
  constructor <;> linarith only [E,W,P]

end Ruler170.Stationary
#print axioms Ruler170.Stationary.Central.defect_bound
