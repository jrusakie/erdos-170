module

public import Ruler170.BandPayment
public import Ruler170.PointwiseBound
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An elementary bound on the multiplier

The two endpoint inequalities have opposite coefficients of Y. They
bound Y on both sides once the adjoint recurrence has bounded W. This
avoids any numerical enclosure of Y beyond the endpoint checks.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped NNReal
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual

namespace Corners
variable {s : Setting} (w : Corners s)

/-- The adjoint equation and its extension only up to 1.2. -/
def Recurrence : Prop :=
  ∀ x ∈ Icc s.b 1.2, s.a*w.W.val x + (∫ y, s.h y * w.W.val (x-y)) = 1

theorem positiveW (x : ℝ) (hx : |x| ≤ 1.2) : 0 ≤ w.W.val x := by
  by_cases l : |x| < s.b
  · rw [w.leftW x l]
  have e : w.W.val |x| = w.W.val x := by
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p,w.even]
  rw [← e]
  have j : |x| ∈ Icc s.b 1.2 := ⟨le_of_not_gt l,hx⟩
  linarith only [w.low.1 _ j,w.high.1 _ j]

theorem cap (rule : w.Recurrence) (x : ℝ) (hx : x ∈ Icc s.b 1.2) :
    w.W.val x ≤ 2 := by
  have I : 0 ≤ ∫ y, s.h y * w.W.val (x-y) := by
    apply integral_nonneg
    intro y
    change 0 ≤ s.h y * w.W.val (x-y)
    by_cases h : y ∈ Icc s.b 1
    · apply mul_nonneg (s.sol.1.nonneg _)
      apply w.positiveW
      have m := s.sol.1.start.1
      apply abs_le.mpr
      constructor <;> linarith only [m,h.1,h.2,hx.1,hx.2]
    rw [s.sol.1.piece.off _ h,zero_mul]
  have l := (abs_le.mp s.sol.1.atom).1
  apply le_of_mul_le_mul_left _ s.sol.1.atom_pos
  linarith only [I,rule x hx,l]

theorem beta (d : Localization.Data s.a s.b s.μ) : |s.β| ≤ 0.01 := by
  apply abs_le.mpr
  constructor <;> linarith only [s.low_beta d,s.high_beta d]

theorem both (rule : w.Recurrence) (d : Localization.Data s.a s.b s.μ)
    (x : ℝ) (hx : x ∈ Icc (-0.11:ℝ) 1.2) : w.W.val x - s.β*w.Y.val x ≤ 7 := by
  by_cases e : x < s.b
  · have l := s.sol.1.start.1
    rw [w.leftY x e,w.leftW x (abs_lt.mpr ⟨by linarith only [l,hx.1],e⟩)]
    norm_num
  have p : x ∈ Icc s.b 1.2 := ⟨le_of_not_gt e,hx.2⟩
  have U := w.cap rule x p
  have G : |w.Y.val x| ≤ 500 := by
    apply abs_le.mpr
    constructor <;> linarith only [U,w.low.1 x p,w.high.1 x p]
  have B : |s.β*w.Y.val x| ≤ 0.01*500 := by
    rw [abs_mul]
    exact mul_le_mul (beta d) G (abs_nonneg _) (by norm_num)
  linarith only [U,(abs_le.mp B).1]

theorem averaged (rule : w.Recurrence) (d : Localization.Data s.a s.b s.μ)
    (k : Tilt) (x : ℝ) (hx : x ∈ Icc (0:ℝ) (21/20)) :
    (mean k.K w.W).val x - s.β*(mean k.K w.Y).val x ≤ 7 := by
  rw [mean_apply,mean_apply,← integral_const_mul,
    ← integral_sub (mean_int _ _ _) ((mean_int _ _ _).const_mul _)]
  refine (integral_mono_ae ((mean_int _ _ _).sub ((mean_int _ _ _).const_mul _))
    (integrable_const (7:ℝ)) ?_).trans_eq ?_
  · filter_upwards [k.band] with z hz
    exact w.both rule d _ ⟨by linarith only [hx.1,hz.2],by linarith only [hx.2,hz.1]⟩
  rw [integral_const,probReal_univ,one_smul]

variable {f v p : ℝ → ℝ} (T : Stationary.Tables f v p)

include T in
theorem source_lower (d : Localization.Data s.a s.b s.μ) (x : ℝ) :
    -10 ≤ s.source x := by
  by_cases h : x ∈ Icc s.b 1
  · have V := (T.inverse_at s.sol.1).norm s.p s.slope.piece 1.75 (by norm_num)
      (fun t ht ↦ by rw [s.slope.eqn t ht,abs_neg]; exact s.sol.1.height t) x
    have B : |s.β*s.p x| ≤ 0.01*(7.726*1.75) := by
      rw [abs_mul]
      exact mul_le_mul (beta d) V (abs_nonneg _) (by norm_num)
    have D := (Split.sandwich s.small s.a s.b s.h s.p x).1
    change -(s.h x + s.β*s.p x) ≤ s.D x at D
    have L : -2 ≤ s.D x := by
      linarith only [D,(abs_le.mp B).2,(abs_le.mp (s.sol.1.height x)).2]
    have A : Real.exp (4*(x-s.b)) ≤ 3^4 := by
      have E : Real.exp (4*(x-s.b)) ≤ Real.exp ((4:ℕ)*1) := by
        apply Real.exp_le_exp.mpr
        norm_num
        linarith only [s.sol.1.start.1,h.2]
      rw [Real.exp_nat_mul] at E
      exact E.trans (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 4)
    have W : weight s.b x ≤ 5 := by unfold weight; linarith only [A]
    unfold Setting.source
    linarith only [mul_le_mul_of_nonneg_left L (weight_pos s.b x).le,W]
  rw [s.source_piece.off _ h]
  norm_num

include T in
theorem charge_lower (d : Localization.Data s.a s.b s.μ) (k : Tilt) (x : ℝ) :
    -13 ≤ (mean k.H s.sourceTest).val x := by
  have M : k.H.real univ ≤ ((1.3:ℝ≥0) • k.K).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (k.dom univ)
  have m : k.K.real univ = 1 := probReal_univ
  rw [measureReal_nnreal_smul_apply,m] at M
  norm_num at M
  rw [mean_apply]
  refine le_trans ?_ (integral_mono (integrable_const (-10:ℝ)) (mean_int _ _ _)
    (fun z ↦ source_lower T d (x-z)))
  rw [integral_const,smul_eq_mul]
  linarith only [M]

include T in
theorem price (d : Localization.Data s.a s.b s.μ) (k : Tilt) (rule : w.Recurrence) :
    (s.tests d k w).Price := by
  intro x hx
  rw [Smoothed.y_apply,Smoothed.g_zero _ (-x) (by linarith only [hx.1]),sub_zero,Smoothed.g_apply]
  change (mean k.K w.W).val x - ((mean k.H s.sourceTest).val x + s.β*(mean k.K w.Y).val x) ≤ 20
  linarith only [w.averaged rule d k x hx,charge_lower T d k x]

end Corners
end Ruler170.Borel

#print axioms Ruler170.Borel.Corners.cap
#print axioms Ruler170.Borel.Corners.price
