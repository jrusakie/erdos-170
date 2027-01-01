module

public import Ruler170.PointCosts

/-!
# Positivity before averaging

Split the positive part in (P1) into two affine inequalities. Both only
need the two endpoint tests and the smaller of the two cluster masses.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual

def weight (b t : ℝ) := 0.055 * Real.exp (4*(t-b))

theorem weight_pos (b t : ℝ) : 0 < weight b t :=
  mul_pos (by norm_num) (Real.exp_pos _)

theorem weight_mono (b : ℝ) : Monotone (weight b) := by
  intro t r e
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

namespace Setting
variable (s : Setting)

def source (t : ℝ) := weight s.b t * s.D t
def positive (t : ℝ) := max (s.source t) 0

theorem piece : Stationary.Piece s.b s.D :=
  Split.piece s.small s.sol.1.piece s.slope.piece

theorem source_piece : Stationary.Piece s.b s.source := by
  obtain ⟨C,c⟩ := s.piece.bdd
  have sm : Measurable (weight s.b) := by unfold weight; fun_prop
  refine ⟨sm.mul s.piece.meas,⟨weight s.b 1 * C, fun t ↦ ?_⟩,
    fun t ht ↦ by rw [source,s.piece.off t ht,mul_zero]⟩
  by_cases ht : t ∈ Icc s.b 1
  · rw [source,abs_mul,abs_of_pos (weight_pos _ _)]
    exact mul_le_mul (weight_mono s.b ht.2) (c t) (abs_nonneg _) (weight_pos _ _).le
  rw [source,s.piece.off t ht,mul_zero,abs_zero]
  exact mul_nonneg (weight_pos _ _).le ((abs_nonneg _).trans (c 0))

theorem source_good : Good s.source := ⟨s.source_piece.meas,s.source_piece.bdd⟩

theorem positive_good : Good s.positive := by
  obtain ⟨C,c⟩ := s.source_piece.bdd
  refine ⟨s.source_piece.meas.max measurable_const,C,fun t ↦ ?_⟩
  rw [positive,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (c t)) ((abs_nonneg _).trans (c t))

def sourceTest : Test := ⟨s.source,s.source_good⟩
def positiveTest : Test := ⟨s.positive,s.positive_good⟩

def endpoint (W Y : Test) (α : ℝ) : Prop :=
  (∀ t ∈ Icc s.b 1.2, 0 ≤ W.val t - α * Y.val t) ∧
  ∀ t ∈ Icc s.b 1,
    1.3 * (weight s.b t * (1/0.6219 - (s.h t + α*s.p t))) ≤ W.val t - α * Y.val t

end Setting

structure Corners (s : Setting) where
  W : Test
  Y : Test
  even : ∀ t, W.val (-t) = W.val t
  leftW : ∀ t, |t| < s.b → W.val t = 0
  leftY : ∀ t, t < s.b → Y.val t = 0
  low : s.endpoint W Y (-0.0048)
  high : s.endpoint W Y 0.0089

namespace Corners
variable {s : Setting} (w : Corners s)

private theorem affine {β x y : ℝ} (l : -0.0048 ≤ β) (h : β ≤ 0.0089)
    (L : 0 ≤ x + (-0.0048)*y) (H : 0 ≤ x + 0.0089*y) : 0 ≤ x + β*y := by
  rcases le_total 0 y with e|e
  · linarith only [L,mul_le_mul_of_nonneg_right l e]
  · linarith only [H,mul_le_mul_of_nonpos_right h e]

theorem endpoints (l : -0.0048 ≤ s.β) (h : s.β ≤ 0.0089) : s.endpoint w.W w.Y s.β := by
  constructor
  · intro t ht
    simpa only [mul_neg,← sub_eq_add_neg] using
      (affine (x := w.W.val t) (y := -w.Y.val t) l h
        (by linarith only [w.low.1 t ht]) (by linarith only [w.high.1 t ht]))
  intro t ht
  have b := affine (x := w.W.val t - 1.3*(weight s.b t * (1/0.6219 - s.h t)))
    (y := 1.3*(weight s.b t * s.p t) - w.Y.val t) l h
    (by linarith only [w.low.2 t ht]) (by linarith only [w.high.2 t ht])
  linarith only [b]

theorem bound (la : 0.6219 ≤ s.A) (l : -0.0048 ≤ s.β) (h : s.β ≤ 0.0089)
    (t : ℝ) (ht : t ∈ Icc (-0.11:ℝ) 1.2) :
    1.3 * s.positive t ≤ w.W.val t - s.β*w.Y.val t := by
  have m : 0.160103 ≤ s.b := s.sol.1.start.1
  by_cases hl : t < s.b
  · rw [Setting.positive,s.source_piece.off t (fun e ↦ hl.not_ge e.1),
      w.leftY t hl,w.leftW t (abs_lt.mpr ⟨by linarith only [ht.1,m],hl⟩)]
    norm_num
  have a : t ∈ Icc s.b 1.2 := ⟨le_of_not_gt hl,ht.2⟩
  obtain ⟨e,f⟩ := w.endpoints l h
  by_cases k : t ≤ 1
  · have e₁ := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ) < 0.6219) la
    have e₂ := (Split.sandwich s.small s.a s.b s.h s.p t).2
    change s.D t ≤ 1/s.A - (s.h t + s.β*s.p t) at e₂
    have e₃ : s.source t ≤ weight s.b t * (1/0.6219 - (s.h t + s.β*s.p t)) :=
      mul_le_mul_of_nonneg_left (e₂.trans (sub_le_sub_right e₁ _)) (weight_pos _ _).le
    rw [Setting.positive,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.3),mul_zero]
    exact max_le ((mul_le_mul_of_nonneg_left e₃ (by norm_num)).trans (f t ⟨a.1,k⟩)) (e t a)
  rw [Setting.positive,s.source_piece.off t (fun e ↦ k e.2),max_self,mul_zero]
  exact e t a

end Corners
end Ruler170.Borel
#print axioms Ruler170.Borel.Corners.bound
