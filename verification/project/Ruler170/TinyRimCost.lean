module

public import Ruler170.TinyInner

/-! Precio del signo adverso sin separar el intervalo por su punto medio. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

def debit (x : ℝ) :=
  9*(|f x| - f x) + 135*(Ioi (40:ℝ)).indicator (fun y ↦ |f y|) x

theorem debit_pos (x : ℝ) : 0 ≤ debit x := by
  have K : 0 ≤ (Ioi (40:ℝ)).indicator (fun y ↦ |f y|) x := by
    exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (le_abs_self _)))
    (mul_nonneg (by norm_num) K)

theorem debit_int : Integrable debit :=
  ((f_int.abs.sub f_int).const_mul 9).add ((f_int.abs.indicator measurableSet_Ioi).const_mul 135)

theorem debit_area : (∫ x, debit x) ≤ 0.93 := by
  rw [show debit = fun x ↦ 9*(|f x| - f x) +
    135*(Ioi (40:ℝ)).indicator (fun y ↦ |f y|) x from rfl,integral_add
    (f:=fun x ↦ 9*(|f x| - f x)) (g:=fun x ↦ 135*(Ioi (40:ℝ)).indicator (fun y ↦ |f y|) x)
    ((f_int.abs.sub f_int).const_mul 9) ((f_int.abs.indicator measurableSet_Ioi).const_mul 135),
    integral_const_mul,integral_const_mul,integral_indicator measurableSet_Ioi]
  linarith only [f_excess,tail_40]

variable {L x y : ℝ}

theorem far_small (h : 358 ≤ L) (d : L-80 ≤ y) : L^4*f y ≤ 18 := by
  have P : 0 < y := by linarith
  have T : L ≤ 1.288*y := by linarith
  refine (mul_le_mul_of_nonneg_left (f_tail (by linarith : 150 ≤ y)).2
    (show 0 ≤ L^4 by positivity)).trans ?_
  field_simp
  have H := pow_le_pow_left₀ (by linarith : 0 ≤ L) T 4
  linarith only [H,pow_pos P 4]

theorem far_large (h : 358 ≤ L) (d : L-190 ≤ y) : L^4*f y ≤ 135 := by
  have P : 0 < y := by linarith
  have T : L ≤ 2.134*y := by linarith
  refine (mul_le_mul_of_nonneg_left (f_tail (by linarith : 150 ≤ y)).2
    (show 0 ≤ L^4 by positivity)).trans ?_
  field_simp
  have H := pow_le_pow_left₀ (by linarith : 0 ≤ L) T 4
  linarith only [H,pow_pos P 4]

theorem negative_cost (h : 358 ≤ L) (a : L-40 ≤ x+y) (n : f x < 0) :
    -(debit x) ≤ L^4*(f x*f y) := by
  have X : x < 150 := lt_of_not_ge (fun B ↦ n.not_ge (f_tail B).1)
  unfold debit
  rw [abs_of_neg n]
  rcases le_or_gt x 40 with c|c
  · rw [indicator_of_notMem (show x ∉ Ioi (40:ℝ) from not_lt.mpr c)]
    linarith only [mul_le_mul_of_nonpos_right (far_small h (by linarith : L-80 ≤ y)) n.le]
  rw [indicator_of_mem (mem_Ioi.mpr c),abs_of_neg n]
  linarith only [n,mul_le_mul_of_nonpos_right (far_large h (by linarith : L-190 ≤ y)) n.le]

theorem pair_cost (h : 358 ≤ L) (a : L-40 ≤ x+y) :
    -(debit x + debit y) ≤ L^4*(f x*f y) := by
  rcases lt_or_ge (f x) 0 with k|k
  · linarith only [debit_pos y,negative_cost h a k]
  rcases lt_or_ge (f y) 0 with j|j
  · linarith only [debit_pos x,negative_cost h (show L-40 ≤ y+x by linarith only [a]) j]
  exact (neg_nonpos.mpr (add_nonneg (debit_pos x) (debit_pos y))).trans (by positivity)

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.debit_area
#check @Ruler170.FinitePoly.Tiny.pair_cost
#print axioms Ruler170.FinitePoly.Tiny.debit_area
#print axioms Ruler170.FinitePoly.Tiny.pair_cost
