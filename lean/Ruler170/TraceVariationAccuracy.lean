module

public import Ruler170.TraceAdjointAccuracy

/-!
# Transport of the first variation to the moving support

The direct term is frozen on the added strip. Both correlations
are moved by translating h, so no regularity of the trial variation
at the boundary is required.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
include S

theorem slope_common {t : ℝ} (ht : t ∈ Icc b₀ 1) :
    |linear a h (padded b slope.val (slope.val b₀)) t + h t| ≤ 1.6e-37 := by
  have T := verified_residuals.narrow.toTables
  have V := Pad.piece T.slope.piece b (slope.val b₀)
  have Q : ∀ t, |padded b slope.val (slope.val b₀) t| ≤ 5.283 :=
    Pad.height T.response (T.response b₀)
  have H := V.size_le S.1.start (by norm_num) Q
  have A := linear_change (axis_left S.1.start S.1.piece) (axis_left centre_mem T.primal)
    (axis_left S.1.start V) S.atom_close S.primal_close Q H t
  obtain ⟨D,E⟩ := Pad.mixed (axis_left S.1.start V) (axis_left centre_mem T.slope.piece)
    (axis_left centre_mem T.primal) T.mesh.height t
  have C := S.pad_cost T.slope.piece T.response
  have L := T.slope.residual t ht
  have eq : padded b slope.val (slope.val b₀) t = slope.val t := by
    have le := (sub_pos.mp (T.arc.locate S).2.2.1).le
    rw [frozen (show t ∈ Icc b 1 from ⟨le.trans ht.1,ht.2⟩),max_eq_right ht.1]
  unfold linear at A L ⊢
  rw [eq] at A ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp A,abs_le.mp D,abs_le.mp E,C,abs_le.mp L,
    abs_le.mp (S.primal_close t)]

theorem slope_padded (t : ℝ) (ht : t ∈ Icc b 1) :
    |linear a h (padded b slope.val (slope.val b₀)) t + h t| ≤ 2.6e-37 := by
  have T := verified_residuals.narrow.toTables
  have V := Pad.piece T.slope.piece b (slope.val b₀)
  have Q : ∀ t, |padded b slope.val (slope.val b₀) t| ≤ 5.283 :=
    Pad.height T.response (T.response b₀)
  obtain ⟨hm,hb,d⟩ := S.freeze_info ht
  have e := le_max_right b₀ t
  have C := S.corr_step V Q e
  have D := S.step_corr V Q e
  have G := S.h_step ht.1 e hm.2
  have A := S.slope_common hm
  have eq : padded b slope.val (slope.val b₀) t =
      padded b slope.val (slope.val b₀) (max b₀ t) := by
    rw [frozen ht,frozen hb,max_eq_right hm.1]
  unfold linear at A ⊢
  rw [eq,abs_le]
  constructor <;> linarith only [abs_le.mp A,abs_le.mp C,abs_le.mp D,abs_le.mp G,d]

theorem p_close {p : ℝ → ℝ} (P : Variation a b h p) (t : ℝ) (ht : t ∈ Icc b 1) :
    |p t - slope.val (max b₀ t)| ≤ 2.1e-36 := by
  have T := verified_residuals.narrow.toTables
  have V := Pad.piece T.slope.piece b (slope.val b₀)
  have E := (T.inverse_at S.1).norm _ (P.piece.sub V) 2.6e-37 (by norm_num)
    (fun x hx ↦ by
      rw [linear_sub S.1.piece P.piece V,P.eqn x hx,abs_sub_comm,sub_neg_eq_add]
      exact S.slope_padded x hx) t
  rw [Pi.sub_apply,frozen ht] at E
  exact E.trans (by norm_num)

theorem p_top {p : ℝ → ℝ} (P : Variation a b h p) (t : ℝ) : |p t| ≤ 5.284 := by
  by_cases e : t ∈ Icc b 1
  · have u := S.p_close P t e
    have E := abs_sub_le (p t) (slope.val (max b₀ t)) 0
    rw [sub_zero,sub_zero] at E
    linarith only [E,u,p_range (max b₀ t)]
  rw [P.piece.off t e,abs_zero]
  norm_num

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @p_close
#print axioms slope_common
#print axioms slope_padded
#print axioms p_close
#print axioms p_top
