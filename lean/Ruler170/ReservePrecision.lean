module

public import Ruler170.ReserveDeltaPrice

/-! Precisión de las dos operaciones bilineales de los perfiles de partida. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact


open Stationary.Solution Gap
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

include S

theorem primal_size : Stationary.size (h-forward.val) ≤ 1e-31 := by
  rw [seed_eq]
  exact ((S.1.piece.sub (widened S h_piece)).size_le S.1.start (by norm_num)
    S.primal_close).trans (by norm_num)

theorem dual_size : Stationary.size (w-dual.val) ≤ 1e-31 :=
  (freeze_size v_piece S.2.1.piece Jets.v_good.bounded (by norm_num) S.w_close S).trans
    (by norm_num)

theorem corr_precise {t : ℝ} (ht : t ≤ 1) :
    |Stationary.corr h w t - topCorr t| ≤ 2e-30 := by
  unfold topCorr
  have w := primal_entry S
  have z := dual_entry S
  have E := z.actual.corr_size z.top (w.actual.sub w.table).integrable t
  rw [w.actual.corr_sub_left w.table z.actual] at E
  have C := w.table.corr_left (z.actual.sub z.table) w.code.bounded t
  rw [w.table.corr_sub_right z.actual z.table] at C
  have B : |approx true forward dual (1+t) - Stationary.corr forward.val dual.val t| ≤ 3e-69 :=
    Jets.corr_close w.code z.code ht
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp C,abs_le.mp B,primal_size S,dual_size S]

omit S in
theorem sub_conv {f g : ℝ → ℝ} {F : Data} (w : Entry b f F)
    (δ : Stationary.size (f-F.val) ≤ 1e-31) (z : Piece b g) (q : ∀ y, |g y| ≤ 7)
    (t : ℝ) : |Jets.conv f g t - Jets.conv F.val g t| ≤ 7e-31 := by
  have e : Jets.conv f g t - Jets.conv F.val g t =
      Stationary.pair (f-F.val) (fun x ↦ g (t-x)) := by
    rw [Jets.conv,Jets.conv,← integral_sub (w.actual.pair_int (z.integrable.comp_sub_left t))
      (w.table.pair_int (z.integrable.comp_sub_left t)),Stationary.pair]
    simp only [Pi.sub_apply,sub_mul]
  rw [e]
  exact (Stationary.pair_left (w.actual.sub w.table).integrable (fun x ↦ q (t-x))).trans
    (by linarith only [δ])

theorem conv_precise {t : ℝ} (ht : t ≤ 2) :
    |Jets.conv h w t - approx false forward dual t| ≤ 2e-30 := by
  have u := primal_entry S
  have z := dual_entry S
  have E := sub_conv u (primal_size S) z.actual z.top t
  have C := sub_conv z (dual_size S) u.table (fun x ↦ (u.code.bounded x).trans (by norm_num)) t
  rw [conv_swap w,conv_swap dual.val] at C
  have B : |approx false forward dual t - Jets.conv forward.val dual.val t| ≤ 3e-69 :=
    ((Jets.near u.code false).error (Jets.near z.code false) ht).trans (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp C,abs_le.mp B]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.primal_size
#check @Reserve.dual_size
#check @Reserve.corr_precise
#check @Reserve.conv_precise
#print axioms Reserve.primal_size
#print axioms Reserve.dual_size
#print axioms Reserve.corr_precise
#print axioms Reserve.conv_precise
