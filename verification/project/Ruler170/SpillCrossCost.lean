module

public import Ruler170.SpillMove

/-! Separación del término mixto de fourth mediante dos escalas recíprocas. -/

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

theorem right_pair {α γ : ℝ} (a : 1 < α) (c : 1 ≤ (α-1)*(γ-1)) (b : ℝ) (f g : Test) :
    Spectral.weight (rightSide b (f+g)) ≤
      α * Spectral.weight (rightSide b f) + γ * Spectral.weight (rightSide b g) := by
  have E := (right_signal b (f+g)).regular.second
  have F := (right_signal b f).regular.second.const_mul α
  have G := (right_signal b g).regular.second.const_mul γ
  unfold Spectral.weight
  rw [← integral_const_mul,← integral_const_mul,← integral_add F G]
  apply integral_mono E (F.add G)
  intro x
  change (rightSide b (f+g) x)^2 ≤ α*(rightSide b f x)^2+γ*(rightSide b g x)^2
  rw [rightSide,add_val,mul_add]
  exact young a c (rightSide b f x) (rightSide b g x)

theorem cross_cost {D R j l h E : ℝ} (p : 0 < E) (u : E ∈ Icc l h)
    (q : 0 ≤ R) (a : D+R*l^2+j*l ≤ 0.33*l) (b : D+R*h^2+j*h ≤ 0.33*h) :
    D*E⁻¹ + R*E+j ≤ 0.33 := by
  apply le_of_mul_le_mul_right _ p
  rw [add_mul,add_mul,mul_assoc D,inv_mul_cancel₀ p.ne',mul_one]
  rcases u.1.eq_or_lt with s|s
  · rw [← s]
    linarith only [a]
  have F := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr u.2)
  have G := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr u.1)
  have T := mul_nonneg (mul_nonneg q (sub_nonneg.mpr u.1)) (sub_nonneg.mpr u.2)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (s.trans_le u.2))
  linarith only [F,G,mul_nonneg T (sub_nonneg.mpr (u.1.trans u.2))]

theorem fit_pair {b P Q R r v t l h : ℝ} (f g : Test)
    (p : Spectral.weight (rightSide b f) ≤ P) (q : Spectral.weight (rightSide b g) ≤ Q)
    (d₁ : P ≤ 0.92 * exp (-4*t)) (d₂ : Q ≤ R * exp (4*t))
    (ht : exp (4*t) ∈ Icc l h) (s : 0 ≤ R)
    (a : 0 < r) (c : 0 ≤ v) (e : 1 ≤ r*v)
    (x : 0.92+R*l^2+(0.92*r+R*v)*l ≤ 0.33*l)
    (y : 0.92+R*h^2+(0.92*r+R*v)*h ≤ 0.33*h) :
    Spectral.weight (rightSide b (f+g)) ≤ 0.33 := by
  have I : 1 < 1+r*exp (4*t) := lt_add_of_pos_right _ (by positivity)
  have J : 0 ≤ 1+v*exp (-4*t) := by positivity
  have H : 1 ≤ ((1+r*exp (4*t))-1)*((1+v*exp (-4*t))-1) := by
    rw [add_sub_cancel_left,add_sub_cancel_left,mul_mul_mul_comm,← exp_add,
      show 4*t + -4*t = 0 by ring,exp_zero,mul_one]
    exact e
  apply (right_pair I H b f g).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (p.trans d₁) (zero_le_one.trans I.le))
    (mul_le_mul_of_nonneg_left (q.trans d₂) J)).trans
  apply le_trans _ (cross_cost (exp_pos _) ht s x y)
  rw [neg_mul,exp_neg]
  field_simp
  exact le_of_eq (by ring)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.right_pair
#check @Wide.cross_cost
#check @Wide.fit_pair
#print axioms Wide.right_pair
#print axioms Wide.cross_cost
#print axioms Wide.fit_pair
