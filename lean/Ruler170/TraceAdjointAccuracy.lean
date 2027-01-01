module

public import Ruler170.TraceAdjointShift

/-!
# Transport of the transpose bound, including the moving endpoint

Freeze the central multiplier at its right value on [b,b₀). The
operator is evaluated at the actual density before moving its argument
back to the central support. Only the small range uses monotonicity.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

theorem frozen {v : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc b 1) :
    padded b v (v b₀) t = v (max b₀ t) := by
  rw [Pad.point ht]
  split
  · rename_i e; rw [max_eq_left e.le]
  · rename_i e; rw [max_eq_right (not_lt.mp e)]

include S

theorem atom_close : |a-a₀| ≤ 8e-40 := by
  have E := verified_residuals.narrow.toTables.arc.locate S
  exact (abs_of_pos E.1).le.trans E.2.1.le

theorem freeze_info {t : ℝ} (ht : t ∈ Icc b 1) :
    max b₀ t ∈ Icc b₀ 1 ∧ max b₀ t ∈ Icc b 1 ∧ max b₀ t - t ≤ 2.36e-39 := by
  have R := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have k := max_le (axis_one centre_mem) ht.2
  refine ⟨⟨le_max_left _ _,k⟩,⟨ht.1.trans (le_max_right _ _),k⟩,?_⟩
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [R.2.1,ht.1]) (by linarith)

theorem adj_freeze {t : ℝ} (ht : t ∈ Icc b 1) :
    |adj a h (padded b dual.val (dual.val b₀)) t -
      adj a h (padded b dual.val (dual.val b₀)) (max b₀ t)| ≤ 1e-38 := by
  rcases le_or_gt b₀ t with e|e
  · rw [max_eq_right e,sub_self,abs_zero]; norm_num
  have T := verified_residuals.narrow.toTables
  have V := Pad.piece T.dual b (dual.val b₀)
  have f := S.freeze_info ht
  have z : b₀ < 2*b := by linarith only [(axis_bounds centre_mem).2,(axis_bounds S.1.start).1]
  have C := S.corr_step V (Pad.height T.height (T.height b₀)) e.le
  rw [max_eq_left e.le] at f
  rw [max_eq_left e.le,adj,adj,frozen ht,frozen f.2.1,max_self,max_eq_left e.le,
    S.symm_front V (e.trans z),S.symm_front V z,add_sub_add_left_eq_sub,abs_sub_comm]
  linarith only [C,f.2.2]

theorem adj_common {t : ℝ} (ht : t ∈ Icc b₀ 1) :
    |adj a h (padded b dual.val (dual.val b₀)) t - 1| ≤ 1.001e-32 := by
  have T := verified_residuals.narrow.toTables
  have V := Pad.piece T.dual b (dual.val b₀)
  have Q : ∀ t, |padded b dual.val (dual.val b₀) t| ≤ 1.3 :=
    Pad.height T.height (T.height b₀)
  have H := V.size_le S.1.start (by norm_num) Q
  have A := adj_change S.1.piece T.primal V S.atom_close S.primal_close Q t
  have D := Pad.dual_difference (axis_left centre_mem T.primal)
    (axis_left centre_mem T.dual) (axis_left S.1.start V) T.mesh.height t
  have C := S.pad_cost T.dual T.height
  have L := T.transpose t ht
  have eq : padded b dual.val (dual.val b₀) t = dual.val t := by
    have le := (sub_pos.mp (T.arc.locate S).2.2.1).le
    rw [frozen (show t ∈ Icc b 1 from ⟨le.trans ht.1,ht.2⟩),max_eq_right ht.1]
  unfold adj at A L ⊢
  rw [eq] at A ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp A,abs_le.mp D,C,H,abs_le.mp L]

theorem adj_padded (t : ℝ) (ht : t ∈ Icc b 1) :
    |adj a h (padded b dual.val (dual.val b₀)) t - 1| ≤ 1.002e-32 := by
  apply (abs_sub_le _ (adj a h (padded b dual.val (dual.val b₀)) (max b₀ t)) _).trans
  exact (add_le_add (S.adj_freeze ht) (S.adj_common (S.freeze_info ht).1)).trans (by norm_num)

theorem w_close (t : ℝ) (ht : t ∈ Icc b 1) :
    |w t - dual.val (max b₀ t)| ≤ 5.1e-32 := by
  have T := verified_residuals.narrow.toTables
  have V := Pad.piece T.dual b (dual.val b₀)
  have E := (T.multipliers.inv S.1).norm _ (S.2.1.piece.sub V) 1.002e-32 (by norm_num)
    (fun x hx ↦ by
      rw [adj_sub S.1.piece S.2.1.piece V,show adj a h w x = 1 from S.2.1.eqn _ hx,
        abs_sub_comm]
      exact S.adj_padded x hx) t
  rw [Pi.sub_apply,frozen ht] at E
  exact E.trans (by norm_num)

theorem w_end : 0.779 ≤ w 1 := by
  have E := S.w_close 1 ⟨axis_one S.1.start,le_rfl⟩
  rw [max_eq_right (axis_one centre_mem)] at E
  linarith only [dual_end,(abs_le.mp E).1]

theorem w_strip {t : ℝ} (ht : t ∈ Icc 0.7297 0.84) : 1.169 ≤ w t := by
  have E := S.w_close t ⟨by linarith only [(axis_bounds S.1.start).2,ht.1],
    ht.2.trans (by norm_num)⟩
  rw [max_eq_right (show b₀ ≤ t by linarith only [(axis_bounds centre_mem).2,ht.1])] at E
  linarith only [dual_strip t ht,(abs_le.mp E).1]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @w_close
#print axioms adj_padded
#print axioms w_close
#print axioms w_end
#print axioms w_strip
