module

public import Ruler170.SpillFilter

/-! Desigualdad de Young en cada retardo y transferencia del coste al soporte fijo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

theorem young {a b : ℝ} (p : 1 < a) (q : 1 ≤ (a-1)*(b-1)) (x y : ℝ) :
    (x+y)^2 ≤ a*x^2+b*y^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr p)
  linarith only [sq_nonneg ((a-1)*x-y),mul_le_mul_of_nonneg_right q (sq_nonneg y)]

variable {k : Tilt} (p : Profiles k) {b : ℝ} (hb : 0.16 ≤ b) (ev : p.Even)
  {α γ : ℝ} (a : 1 < α) (c : 1 ≤ (α-1)*(γ-1)) (d : 0 ≤ γ)
include hb ev a c d

theorem single_pair (f g : Test) (i : Fin 2) :
    Spectral.weight (contours p b f g i) ≤
      α * Spectral.weight (products p.T (turn (left b f)) i) +
      γ * Spectral.weight (products p.T (rightSide b g) i) := by
  let F := products p.T (turn (left b f)) i
  let G := products p.T (rightSide b g) i
  have U : Signal F := (turn_signal (left_signal b f)).apply (p.T i)
  have V : Signal G := (right_signal b g).apply (p.T i)
  have E := (contour_valid p b f g i).regular.second
  change _ ≤ α * Spectral.weight F + γ * Spectral.weight G
  rw [← turn_weight F]
  have L := (turn_signal U).regular.second.const_mul α
  have R := V.regular.second.const_mul γ
  unfold Spectral.weight
  rw [← integral_const_mul,← integral_const_mul,← integral_add L R]
  apply integral_mono E (L.add R)
  intro x
  change contours p b f g i x ^ 2 ≤ α*(turn F x)^2+γ*(G x)^2
  by_cases h : x ∈ Icc (b-p.width) (1+p.width)
  · rw [both_actions hb p ev f g i h]
    exact young a c _ _
  have z : contours p b f g i x = 0 := by
    simp only [contours,Pi.add_apply,indicator_of_notMem h,zero_mul,add_zero]
  rw [z]
  have H := zero_lt_one.trans a
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (add_nonneg (mul_nonneg H.le (sq_nonneg (turn F x))) (mul_nonneg d (sq_nonneg (G x))))

theorem pair_bound (L : Light k) (f g : Test) :
    Shares.power (contours p b f g) ≤
      1.001*(α * Spectral.weight (left b f) + γ * Spectral.weight (rightSide b g)) := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ single_pair p hb ev a c d f g i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at H
  apply H.trans
  have T := contract (turn_signal (left_signal b f)) p ev L
  rw [turn_weight] at T
  apply (add_le_add (mul_le_mul_of_nonneg_left T (zero_lt_one.trans a).le)
    (mul_le_mul_of_nonneg_left (contract (right_signal b g) p ev L) d)).trans_eq
  ring

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.single_pair
#check @Wide.pair_bound
#print axioms Wide.single_pair
#print axioms Wide.pair_bound
