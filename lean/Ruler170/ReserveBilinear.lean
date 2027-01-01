module

public import Ruler170.ReserveSlice

/-! Las segundas diferencias con p cuestan el producto de las dos cotas. -/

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



theorem slice_smooth {g : ℝ → ℝ} {a L C : ℝ} (P : Piece a g)
    {f : Test} {x z : ℝ} (p : 0 ≤ z)
    (t : Stationary.size (inc g z) ≤ L*z) (n : 0 ≤ C)
    (s : ∀ y ∈ Icc (a-z) 1, |inc f.val z (y-x)| ≤ C*z) :
    |Shift.second (Borel.slice (signed g P.integrable) f).val x z| ≤ L*C*z^2 := by
  refine (distribute_bound P.integrable f x z
    ((inc_piece P p).integrable.abs.mul_const (C*z)) ?_).trans ?_
  · intro y
    by_cases h : y ∈ Icc (a-z) 1
    · exact mul_le_mul_of_nonneg_left (s y h) (abs_nonneg _)
    rw [inc_off P p h,abs_zero,zero_mul,zero_mul]
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right t (mul_nonneg n p)).trans_eq (by ring)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem pp_second {z : ℝ} (hz : |z| ≤ 0.11) :
    |Shift.second (Borel.slice u.P (right u.P u.W)).val 0 z| ≤ 576*z^2 := by
  rw [← Shift.second_abs,← sq_abs z,show (576:ℝ) = 24 * 24 by norm_num]
  apply slice_smooth u.slope (abs_nonneg _) (p_shift d (abs_nonneg _)) (by norm_num)
  intro y hy
  exact kappa_step d (abs_nonneg _) (by linarith only [hy.1,hz,(begin_bound d).1])
    (by linarith only [hy.2,hz])

theorem centered_second {x z : ℝ} (hx : |x| ≤ 0.11) (hz : |z| ≤ 0.05) :
    |Shift.second (Borel.slice u.P u.Z₁).val x z| ≤ 1272*z^2 := by
  rw [← Shift.second_abs,← sq_abs z,show (1272:ℝ) = 24 * 53 by norm_num]
  apply slice_smooth u.slope (abs_nonneg _) (p_shift d (abs_nonneg _)) (by norm_num)
  intro y hy
  exact center_step d (abs_nonneg _) (by linarith only [(abs_le.mp hx).1,hy.2,hz])

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.slice_smooth
#check @Reserve.pp_second
#check @Reserve.centered_second
#print axioms Reserve.slice_smooth
#print axioms Reserve.pp_second
#print axioms Reserve.centered_second
