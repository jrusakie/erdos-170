module

public import Ruler170.TinyScale

/-! Los tres precios a la vez para cualquier factor de normalización entre cero y uno. -/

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

variable {c L : ℝ} (h : 358 ≤ L)

theorem reduce_fees {p : Pair} (a : 0 ≤ c) (i : Fin 2) :
    size (reduce c p i) = c*size (p i) ∧ firstAbs (reduce c p i) = c*firstAbs (p i) ∧
    secondAbs (reduce c p i) = c*secondAbs (p i) := by
  simp only [Filtration.size,firstAbs,secondAbs,reduce,abs_mul,abs_of_nonneg a,mul_assoc,
    integral_const_mul,and_self]

include h

theorem small_rates (a : 0 ≤ c) (b : c ≤ 1) : Rates (reduce c (raw L)) (0.055/L) := by
  have P : 0 < L := by linarith
  let R := 0.055/L
  let p := reduce c (raw L)
  let m := fun i : Fin 2 ↦ if i = 0 then (1.086:ℝ) else 0.001
  have V (i : Fin 2) :
      basicFee (size (p i)) (R*firstAbs (p i)) (R^2*secondAbs (p i)) ^ 2 ≤
        basicFee (m i) 0.001 0.00001 ^ 2 ∧
      nearFee (size (p i)) (R*firstAbs (p i)) ^ 2 ≤ nearFee (m i) 0.001 ^ 2 ∧
      lateFee (size (p i)) (R*firstAbs (p i)) ^ 2 ≤ lateFee (m i) 0.001 ^ 2 := by
    obtain ⟨x,y,z⟩ := fee_bounds h i
    obtain ⟨u,v,w⟩ := reduce_fees (p:=raw L) a i
    have X : size (p i) ≤ m i := u.trans_le ((mul_le_of_le_one_left (size_nn _) b).trans x)
    have Y : R*firstAbs (p i) ≤ 0.001 := by
      unfold p
      rw [v,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left y a).trans (mul_le_of_le_one_left (by norm_num) b)
    have Z : R^2*secondAbs (p i) ≤ 0.00001 := by
      unfold p
      rw [w,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left z a).trans (mul_le_of_le_one_left (by norm_num) b)
    have : 0 < R := by unfold R;positivity
    have := size_nn (p i)
    have := first_nn (p i)
    have := second_nn (p i)
    unfold basicFee nearFee lateFee
    exact ⟨pow_le_pow_left₀ (by positivity) (by linarith only [X,Y,Z]) 2,
      pow_le_pow_left₀ (by positivity) (by linarith only [X,Y]) 2,
      pow_le_pow_left₀ (by positivity) (by linarith only [X,Y]) 2⟩
  refine ⟨(Finset.sum_le_sum (fun i _ ↦ (V i).1)).trans ?_,
    (Finset.sum_le_sum (fun i _ ↦ (V i).2.1)).trans ?_,
    (Finset.sum_le_sum (fun i _ ↦ (V i).2.2)).trans ?_⟩ <;>
    norm_num [Fin.sum_univ_two,m,basicFee,nearFee,lateFee]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.small_rates
#print axioms Ruler170.FinitePoly.Tiny.small_rates
