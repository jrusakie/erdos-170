module

public import Ruler170.RapidSweeps

/-! A fixed number of sweeps as a function of the bit request. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Rapid.Construct
open Stationary Exact Enclose

def rounds (k : ℕ) := (k+2)/3 + 3
def precision (n : ℕ) := (n+1)/2 + 14

theorem tol (n : ℕ) : (tolerance n:ℝ) = (1/2:ℝ)^(precision n) := by
  simp [tolerance,precision]

theorem tol_small (n : ℕ) : 0.005*(1/2:ℝ)^(precision n) ≤ 0.000001 := by
  have H := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 14 ≤ precision n by unfold precision; omega)
  linarith only [H]

variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
include S

theorem sweep_error (k j : ℕ) (t : ℝ) :
    |sweeps k j t - Stationary.cut (right k) w t| ≤
      1.3*(1/8:ℝ)^j + 0.0013*(1/2:ℝ)^k := by
  induction j generalizing t with
  | zero =>
    rw [sweeps,Pi.zero_apply,zero_sub,abs_neg,pow_zero,mul_one]
    exact (clip_bound S k t).trans (le_add_of_nonneg_right (by positivity))
  | succ j ih =>
    have H := advance_error k (sweep_piece k j) (S.2.1.piece.cut_at (right k))
      (show 0 ≤ 0.00025*(1/2:ℝ)^k by positivity)
      (show 0 ≤ 1.3*(1/8:ℝ)^j + 0.0013*(1/2:ℝ)^k by positivity) ih (clip_error S k) t
    rw [sweeps,pow_succ]
    linarith only [H, show 0 < (1/8:ℝ)^j by positivity, show 0 < (1/2:ℝ)^k by positivity]

theorem adjoint_error (k : ℕ) (x : ℝ) (hx : x ∈ Icc (right k:ℝ) 1) :
    |sweeps k (rounds k) x - w x| ≤ 0.005*(1/2:ℝ)^k := by
  have H := sweep_error S k (rounds k) x
  rw [Stationary.cut,indicator_of_mem hx,show (1/8:ℝ)=(1/2:ℝ)^3 by norm_num,← pow_mul] at H
  have E := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show k+9 ≤ 3*rounds k by unfold rounds; omega)
  rw [pow_add] at E
  linarith only [H,E,show 0 < (1/2:ℝ)^k by positivity]

end Ruler170.Rapid.Construct
#check @Ruler170.Rapid.Construct.adjoint_error
#print axioms Ruler170.Rapid.Construct.adjoint_error
