module

public import Ruler170.ReserveCenterGain

/-! Control de la traslación de la variación y del error en el átomo. -/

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


open Gap

theorem slice_shift_bound {s t C : ℝ} {g : ℝ → ℝ} (P : Piece s g)
    (f : Test) (h : ∀ y ∈ Icc s 1, |inc f.val t y| ≤ C) :
    |(Borel.slice (signed g P.integrable) f).val (-t) -
      (Borel.slice (signed g P.integrable) f).val 0| ≤ Stationary.size g*C := by
  rw [left_eval,left_eval,← integral_sub (left_int P.integrable _ _) (left_int P.integrable _ _),
    ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le (P.integrable.abs.mul_const C) (ae_of_all _ fun y ↦ ?_)).trans ?_
  · rw [norm_eq_abs,sub_zero,sub_neg_eq_add,← mul_sub,abs_mul]
    by_cases q : y ∈ Icc s 1
    · exact mul_le_mul_of_nonneg_left (h y q) (abs_nonneg _)
    rw [P.off y q,abs_zero,zero_mul,zero_mul]
  rw [integral_mul_const]
  exact le_rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem tangent_change {t : ℝ} (h : t ∈ Icc (0:ℝ) 0.16) :
    |tangentD (-t) - tangentD 0| ≤ 100 := by
  obtain ⟨_,Q⟩ := d.stationary
  have P := slice_shift_bound (t := t) u.slope u.W (C := 1.12)
    (fun y hy ↦ (adj_step d h.1 hy.1 (by linarith only [hy.2,h.2])).trans
      (by linarith only [h.2]))
  have H := slice_shift_bound (t := t) u.primal u.Y (C := 15.36)
    (fun y hy ↦ (Y_step d h.1 hy.1 (by linarith only [hy.2,h.2])).trans
      (by linarith only [h.2]))
  have B := Q.1.piece.size_le Q.1.start (by norm_num) (primal_entry Q).top
  rw [tangent_at d,tangent_at d,Front.P,Front.H,abs_le]
  constructor <;> linarith only [abs_le.mp P,abs_le.mp H,p_area d,B]

theorem tangent_scale (t : ℝ) :
    tangentD t = 50 * (fixedD 0.01 t - fixedD (-0.01) t) := by
  have E (y : ℝ) : fixedD y = Gap.profile u u.W u.Y y := by
    rw [fixedD,basis_eq d]
    rfl
  rw [tangent_at d]
  simp only [E,Gap.profile,slice_add,slice_smul,_root_.map_sub,map_smul,
    add_val,sub_val,scale_val]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.tangent_change
#check @Reserve.tangent_scale
#print axioms Reserve.tangent_change
#print axioms Reserve.tangent_scale
