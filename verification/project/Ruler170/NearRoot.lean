module

public import Ruler170.NearPoly

/-! Aproximaciones bilaterales en todo el intervalo ensanchado, también cerca de 0,05. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


theorem power_fit {a c x : ℝ} (p : |a-c| ≤ 1e-7) (q : |c| ≤ 2) (e : |x| ≤ 1) :
    |a * exp (2*x) - c * Wide.approx x ^ 2| ≤ 2e-6 := by
  obtain ⟨H,L⟩ := exp_small e
  have E : |exp x| ≤ 2.72 := by rwa [abs_of_pos (exp_pos x)]
  have F : |Wide.approx x| ≤ 2.73 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp E,abs_le.mp H]
  rw [show a*exp (2*x) - c * Wide.approx x ^ 2 =
    (a-c)*exp x^2 + c*(exp x-Wide.approx x)*(exp x+Wide.approx x) by
      rw [two_mul,exp_add]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_pow,abs_mul,abs_mul]
  have z := (abs_add_le ..).trans (add_le_add E F)
  exact (add_le_add (mul_le_mul p (pow_le_pow_left₀ (abs_nonneg _) E 2)
      (sq_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul q H (abs_nonneg _) (by norm_num)) z
      (abs_nonneg _) (by norm_num))).trans (by norm_num)

structure WeightFit (b x : ℝ) : Prop where
  up : |√(Borel.weight b x) - ev upRow x| ≤ 6e-6
  down : |(√(Borel.weight b x))⁻¹ - ev downRow x| ≤ 6e-6
  upCap : √(Borel.weight b x) ≤ 4
  downCap : (√(Borel.weight b x))⁻¹ ≤ 15

theorem weighted_fit {b x : ℝ} (p : b ≤ b₀) (h : b₀-b ≤ 1e-30) (hx : x ∈ window) :
    WeightFit b x := by
  have C := center_range p h
  have c : 0 < center b := lt_of_lt_of_le (by norm_num) C.1
  have J : |center b - 0.5217298426| ≤ 1e-7 :=
    abs_le.mpr ⟨by linarith only [C.1],by linarith only [C.2]⟩
  have K : |(center b)⁻¹ - 1.916700787| ≤ 1e-7 := by
    rw [← one_div,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ c,div_le_iff₀ c]
    constructor <;> linarith only [C.1,C.2]
  have R : √(Borel.weight b x) = center b * exp (2*(x-0.56)) := by
    rw [Ruler170.Wirtinger.Trace.weighted,RawPrice.center,mul_assoc,← exp_add]
    congr 2
    ring
  have S : (√(Borel.weight b x))⁻¹ = (center b)⁻¹ * exp (2*(0.56-x)) := by
    rw [R,mul_inv,← exp_neg,show -(2*(x-0.56)) = 2*(0.56-x) by ring]
  have A : |x-0.56| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have D := (abs_sub_comm ..).trans_le A
  have M {z : ℝ} (k : |z| ≤ 1) : exp (2*z) ≤ 2.72^2 := by
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ (exp_pos z).le (exp_small k).2 _
  constructor
  · rw [R]
    exact (abs_sub_le ..).trans ((add_le_add (power_fit J (by norm_num) A)
      (up_bound hx)).trans (by norm_num))
  · rw [S]
    exact (abs_sub_le ..).trans ((add_le_add (power_fit K (by norm_num) D)
      (down_bound hx)).trans (by norm_num))
  · rw [R]
    exact (mul_le_mul C.2 (M A) (exp_pos _).le (by norm_num)).trans (by norm_num)
  rw [S]
  exact (mul_le_mul (show (center b)⁻¹ ≤ 2 by linarith only [(abs_le.mp K).2]) (M D)
    (exp_pos _).le (by norm_num)).trans (by norm_num)

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.power_fit
#check @NearPrice.weighted_fit
#print axioms NearPrice.power_fit
#print axioms NearPrice.weighted_fit
