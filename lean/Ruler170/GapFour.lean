module

public import Ruler170.GapEntry

/-! Los cuatro perfiles exactos frente a los generadores de la tabla fija. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

include S

theorem widened {f : ℝ → ℝ} (p : Piece b₀ f) : Piece b f := by
  have l := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  exact ⟨p.meas,p.bdd,fun t z ↦ p.off t (fun j ↦ z ⟨l.trans j.1,j.2⟩)⟩

theorem entry_freeze {f : ℝ → ℝ} {F : Data} (p : Piece b f)
    (q : Piece b₀ F.val) (c : Jets.Good F)
    (d : ∀ t ∈ Icc b 1, |f t - F.val (max b₀ t)| ≤ 1e-13) :
    Entry b f F := by
  refine ⟨p,widened S q,c,?_,(freeze_size q p c.bounded (by norm_num) d S).trans (by norm_num)⟩
  intro t
  by_cases a : t ∈ Icc b 1
  · have e := abs_sub_le (f t) (F.val (max b₀ t)) 0
    rw [sub_zero,sub_zero] at e
    linarith only [e,d _ a,c.bounded (max b₀ t)]
  rw [p.off t a,abs_zero]
  norm_num

theorem primal_entry : Entry b h forward := by
  have C : Piece b₀ forward.val := by rw [seed_eq]; exact h_piece
  refine ⟨S.1.piece,widened S C,Jets.h_good,fun x ↦ ?_,?_⟩
  · rw [abs_of_nonneg (S.1.nonneg x)]
    exact (S.h_top x).trans (by norm_num)
  rw [seed_eq]
  exact ((S.1.piece.sub (widened S h_piece)).size_le S.1.start (by norm_num)
    S.primal_close).trans (by norm_num)

theorem dual_entry : Entry b w dual :=
  entry_freeze S S.2.1.piece v_piece Jets.v_good (fun x hx ↦ (S.w_close _ hx).trans (by norm_num))

include P

theorem slope_entry : Entry b g slope :=
  entry_freeze S P.piece p_piece Jets.p_good (fun x hx ↦ (S.p_close P _ hx).trans (by norm_num))

theorem response_entry : Entry b (Yinside S P) yData :=
  entry_freeze S (responseCut_piece b (S.answerY P)) y_piece Jets.y_good
    (fun x hx ↦ by rw [Y_eq S P hx.2]; exact chosen_close S P x hx)

theorem response_at :
    |Yinside S P b - yData.val b₀| ≤ 1e-13 := by
  have a : b ≤ b₀ := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  rw [Y_eq S P (axis_one S.1.start)]
  have l := chosen_close S P b ⟨le_rfl,axis_one S.1.start⟩
  rw [max_eq_left a] at l
  exact l

omit P in
theorem dual_at : |w b - dual.val b₀| ≤ 1e-13 := by
  have a : b ≤ b₀ := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  have l := S.w_close b ⟨le_rfl,axis_one S.1.start⟩
  rw [max_eq_left a] at l
  exact l.trans (by norm_num)

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.primal_entry
#check @Gap.dual_entry
#check @Gap.slope_entry
#check @Gap.response_entry
#check @Gap.response_at
#check @Gap.dual_at
#print axioms Gap.primal_entry
#print axioms Gap.dual_entry
#print axioms Gap.slope_entry
#print axioms Gap.response_entry
#print axioms Gap.response_at
#print axioms Gap.dual_at
