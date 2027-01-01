module

public import Ruler170.GapOffset

/-! Estabilidad de la correlación y de la convolución bajo perturbaciones en L¹. -/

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

/-- La tabla empieza en b₀, pero se extiende por cero hasta el nudo móvil b. -/
structure Entry (b : ℝ) (f : ℝ → ℝ) (F : Data) : Prop where
  actual : Piece b f
  table : Piece b F.val
  code : Jets.Good F
  top : ∀ x, |f x| ≤ 7
  delta : Stationary.size (f-F.val) ≤ 1e-13

def operation (r : Bool) (F G : Data) : Jets.Train :=
  Jets.mix (Jets.source F r false) (Jets.source G false false)

def approx (r : Bool) (F G : Data) (t : ℝ) :=
  Jets.evalT (operation r F G) (Jets.S*Jets.S) t

variable {b : ℝ} {f g : ℝ → ℝ} {F G : Data}

theorem Entry.corr (w : Entry b f F) (z : Entry b g G) {t : ℝ} (ht : t ≤ 1) :
    |Stationary.corr f g t - approx true F G (1+t)| ≤ 2e-12 := by
  have E := z.actual.corr_size z.top (w.actual.sub w.table).integrable t
  rw [w.actual.corr_sub_left w.table z.actual] at E
  have C := w.table.corr_left (z.actual.sub z.table) w.code.bounded t
  rw [w.table.corr_sub_right z.actual z.table] at C
  have B : |approx true F G (1+t) - Stationary.corr F.val G.val t| ≤ 3e-69 :=
    Jets.corr_close w.code z.code ht
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp C,abs_le.mp B,w.delta,z.delta]

theorem conv_swap (f g : ℝ → ℝ) (t : ℝ) : Jets.conv f g t = Jets.conv g f t := by
  rw [Jets.conv,Jets.conv,← integral_sub_left_eq_self (fun x ↦ g x * f (t-x)) volume t]
  simp only [sub_sub_cancel,mul_comm]

theorem Entry.first_conv (w : Entry b f F) (z : Piece b g) (q : ∀ y, |g y| ≤ 7)
    (t : ℝ) : |Jets.conv f g t - Jets.conv F.val g t| ≤ 7e-13 := by
  have e : Jets.conv f g t - Jets.conv F.val g t =
      Stationary.pair (f-F.val) (fun x ↦ g (t-x)) := by
    rw [Jets.conv,Jets.conv,← integral_sub (w.actual.pair_int (z.integrable.comp_sub_left t))
      (w.table.pair_int (z.integrable.comp_sub_left t)),Stationary.pair]
    simp only [Pi.sub_apply,sub_mul]
  rw [e]
  exact (Stationary.pair_left (w.actual.sub w.table).integrable (fun x ↦ q (t-x))).trans
    (by linarith only [w.delta])

theorem Entry.conv (w : Entry b f F) (z : Entry b g G) {t : ℝ} (ht : t ≤ 2) :
    |Jets.conv f g t - approx false F G t| ≤ 2e-12 := by
  have E := w.first_conv z.actual z.top t
  have C := z.first_conv w.table (fun x ↦ (w.code.bounded x).trans (by norm_num)) t
  rw [conv_swap g,conv_swap G.val] at C
  have B : |approx false F G t - Jets.conv F.val G.val t| ≤ 3e-69 :=
    ((Jets.near w.code false).error (Jets.near z.code false) ht).trans (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp C,abs_le.mp B]

theorem Entry.conv_bound (w : Entry b f F) (z : Entry b g G)
    (h : b ∈ axis) (t : ℝ) : |Jets.conv f g t| ≤ 49 := by
  exact (Stationary.pair_left w.actual.integrable (f := fun x ↦ g (t-x))
    (fun x ↦ z.top (t-x))).trans
    (by linarith only [w.actual.size_le h (by norm_num) w.top])

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Entry.corr
#check @Gap.Entry.conv
#check @Gap.Entry.conv_bound
#print axioms Gap.Entry.corr
#print axioms Gap.Entry.conv
#print axioms Gap.Entry.conv_bound
