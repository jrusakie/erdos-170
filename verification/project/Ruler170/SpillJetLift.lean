module

public import Ruler170.SpillJetY
public import Ruler170.TraceChosen

/-! Transporte del perfil y de la adjunta a ambos lados de b, antes de promediar. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

open Ruler170.Wirtinger.Trace
include S

theorem rim_pair {f g : ℝ → ℝ} (F : Piece b f) (G : Piece b₀ g)
    (H : ∀ t, |g t| ≤ 6) (C : ∀ t ∈ Icc b 1, |f t - g (max b₀ t)| ≤ 1e-13)
    (x : ℝ) : |symm f h x - symm g Exact.Short.seed.val x| ≤ 3e-13 := by
  have T := verified_residuals.narrow.toTables
  have p := freeze_size G F H (by norm_num) C S
  have e := symm_left_change F G S.1.piece
    (fun t ↦ by rw [abs_of_nonneg (S.1.nonneg _)]; exact S.h_top t) x
  have b' : b ≤ b₀ := (sub_pos.mp (T.arc.locate S).2.2.1).le
  have q : Piece b Exact.Short.seed.val := ⟨T.primal.meas,T.primal.bdd,
    fun t a ↦ T.primal.off t (fun j ↦ a ⟨b'.trans j.1,j.2⟩)⟩
  have f₁ := (S.1.piece.sub q).size_le S.1.start (by norm_num) S.primal_close
  have e' := symm_right_change S.1.piece T.primal G H x
  apply (abs_sub_le _ (symm g h x) _).trans
  linarith only [e,e',p,f₁]

theorem rim_seed {f : ℝ → ℝ} (F : Piece b f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (right (signed f F.integrable) S.extension).val x = ∫ y, f y * S.seed.val (x-y) := by
  let A : Test := ⟨f,F.meas,F.bdd⟩
  rw [Affine.AtZero.low_eval (f := A) F.integrable]
  change (∫ y, f y * S.extension.val (x-y)) = _
  apply integral_congr_ae
  filter_upwards with y
  by_cases e : y ∈ Icc b 1
  · have u : |x-y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [hx.1,hx.2,e.1,e.2,S.1.start_pos]
    rw [S.extension_agrees _ u,S.seed_eval]
  rw [F.off _ e,zero_mul,zero_mul]

theorem rim_stencil (P : Variation a b h p) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (S.stencil (S.answerY P)).val x =
      symm (responseCut b 1 (S.answerY P)).val h x := by
  rw [← S.stencil_symm (responseCut_piece b (S.answerY P)),stencil_eval,stencil_eval]
  have C (z : ℝ) (e : z ≤ 1) : (responseCut b 1 (S.answerY P)).val z = (S.answerY P).val z := by
    rcases le_or_gt b z with i|i
    · exact responseCut_at _ ⟨i,e⟩
    rw [responseCut_off _ (fun j ↦ i.not_ge j.1),(S.answerY_ok P).off _ (fun j ↦ i.not_ge j.1)]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards with y
  · by_cases j : y ∈ Icc b 1
    · rw [C _ (by linarith only [j.2,hx.1] : y-x ≤ 1)]
    rw [S.1.off _ j,zero_mul,zero_mul]
  by_cases j : y ∈ Icc b 1
  · rw [C _ (by linarith only [j.1,hx.2,S.1.start_pos] : x-y ≤ 1)]
  rw [S.1.off _ j,zero_mul,zero_mul]

theorem rim_height {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(right (signed h S.1.integrable) S.extension).val x -
      symm dual.val Exact.Short.seed.val x| ≤ 3e-13 := by
  have T := verified_residuals.narrow.toTables
  rw [S.rim_seed S.1.piece hx,S.seed_integral]
  exact S.rim_pair S.2.1.piece T.dual (fun t ↦ (T.height t).trans (by norm_num))
    (fun t h ↦ (S.w_close t h).trans (by norm_num)) x

theorem rim_variation (P : Variation a b h p) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |((S.stencil (S.answerY P)).val x - (right (signed p P.piece.integrable) S.extension).val x) -
      (symm yData.val Exact.Short.seed.val x - symm dual.val slope.val x)| ≤ 4e-13 := by
  rw [S.rim_stencil P hx,S.rim_seed P.piece hx,S.variation_seed P]
  have C := S.rim_pair (responseCut_piece b (S.answerY P)) y_piece
    chosen_table.core.height (fun t ht ↦ by rw [responseCut_at _ ht]; exact chosen_close S P t ht) x
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp C,abs_le.mp (S.symm_load_tables P x)]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @rim_height
#check @rim_variation
#print axioms rim_height
#print axioms rim_variation
