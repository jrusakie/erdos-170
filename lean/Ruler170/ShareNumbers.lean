module

public import Ruler170.Hyperbolic

/-!
# Two rational constants for the directed and reflected lags

Use just b ≥ 0.160103 and width ≤ 0.055. For the exponential
six terms would not suffice. For the hyperbolic cosine start from
sinh z ≤ z cosh z and double seven times.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

theorem directed {t : ℝ} (h : 0.160103 ≤ t) : exp (-2*t) ≤ 0.726 := by
  have E := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.320206) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at E
  have r := exp_le_exp.mpr (show (0.320206:ℝ) ≤ 2*t by linarith only [h])
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [E,r]

theorem tiny : cosh 0.012340625 ≤ 1.0000761543 := by
  have h : (0:ℝ) ≤ 0.012340625 := by norm_num
  have a := pow_le_pow_left₀ (sinh_nonneg_iff.mpr h) (tanh_form h) 2
  rw [mul_pow,cosh_sq] at a
  apply le_of_sq_le_sq _ (by norm_num)
  rw [cosh_sq]
  linarith only [a]

theorem twice {x y a b : ℝ} (h : cosh x ≤ a) (e : y = 2*x) (l : 2*a^2-1 ≤ b) :
    cosh y ≤ b := by
  have H := pow_le_pow_left₀ (cosh_pos x).le h 2
  rw [e,cosh_two_mul]
  linarith only [cosh_sq x,H,l]

theorem reflected {z : ℝ} (h : |z| ≤ 1.5796) : cosh z ≤ 2.53 := by
  have e : |z| ≤ |(1.5796:ℝ)| := h.trans (le_abs_self _)
  have a : cosh 0.02468125 ≤ 1.0003046288 := twice tiny (by norm_num) (by norm_num)
  have b : cosh 0.0493625 ≤ 1.0012187008 := twice a (by norm_num) (by norm_num)
  have c : cosh 0.098725 ≤ 1.0048777737 := twice b (by norm_num) (by norm_num)
  have d : cosh 0.19745 ≤ 1.0195586802 := twice c (by norm_num) (by norm_num)
  have f : cosh 0.3949 ≤ 1.0789998048 := twice d (by norm_num) (by norm_num)
  have g : cosh 0.7898 ≤ 1.3284811576 := twice f (by norm_num) (by norm_num)
  exact (cosh_le_cosh.mpr e).trans (twice g (by norm_num) (by norm_num))

end Ruler170.Shares
#print axioms Ruler170.Shares.directed
#print axioms Ruler170.Shares.reflected
