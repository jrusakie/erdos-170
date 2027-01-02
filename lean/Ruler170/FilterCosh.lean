module

public import Ruler170.FilterSignCaps

/-! Resto homogéneo del coseno hiperbólico y una cota para el factor de traslación. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real

def trunc (z : ℝ) := 1+z^2/2+z^4/24

theorem cosh_cost {z : ℝ} (h : |z| ≤ 0.22) :
    |cosh z-trunc z| ≤ 0.0014*z^6 := by
  have E : |z| ≤ 1 := h.trans (by norm_num)
  have F := abs_le.mp (Real.exp_bound E (n := 8) (by decide))
  have G := abs_le.mp (Real.exp_bound (x:=-z) (by rwa [abs_neg]) (n := 8) (by decide))
  have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) h 2)
    (show 0 ≤ z^6 by positivity)
  rw [sq_abs] at H
  rw [trunc,Real.cosh_eq,abs_le]
  norm_num [Finset.sum_range_succ,Nat.factorial,Even.pow_abs (show Even 8 by decide)] at F G
  constructor <;> linarith only [F.1,F.2,G.1,G.2,H,show 0 ≤ z^6 by positivity]

def theta (a : ℝ) := (a/0.22)^2

theorem tilt_cost {a x y : ℝ} (l : a ∈ Icc (0:ℝ) 0.22)
    (h : x ∈ Icc (0:ℝ) 1) (k : |y| ≤ x) :
    |cosh (a*y)-trunc (a*y)| ≤ theta a^2*(0.00000016*x^6) := by
  have p := l.1
  have j := h.1
  have H : |a*y| ≤ 0.22 := by
    rw [abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_right p (k.trans h.2)).trans l.2
  apply (cosh_cost H).trans
  have A := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) k 6)
    (show 0 ≤ a^6 by positivity)
  rw [Even.pow_abs (show Even 6 by decide)] at A
  have B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p l.2 2)
    (show 0 ≤ a^4*x^6 by positivity)
  unfold theta
  have W : 0 ≤ a^4*x^6 := by positivity
  ring_nf at A B W ⊢
  linarith only [A,B,W]

theorem exp_floor {z : ℝ} (l : 0 ≤ z) (u : z ≤ 2) :
    1.3-0.143*z+0.007*z^2 ≤ 1.3*exp (-0.11*z) := by
  have E : |-0.11*z| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have F := (abs_le.mp (Real.exp_bound E (n := 4) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg l] at F
  have J := mul_le_mul_of_nonneg_right u (sq_nonneg z)
  have K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l u 2) (sq_nonneg z)
  ring_nf at F J K ⊢
  linarith only [F,sq_nonneg z,J,K]

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.tilt_cost
#check @Ruler170.FinitePoly.exp_floor
#print axioms Ruler170.FinitePoly.tilt_cost
#print axioms Ruler170.FinitePoly.exp_floor
