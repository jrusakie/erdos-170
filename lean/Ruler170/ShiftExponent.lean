module

public import Ruler170.ShiftLedger

/-! Cotas del peso en ambos sentidos con una suma entera de Taylor en cada extremo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

namespace Grid

def den : ℕ := 371589120000000000000000000000

def num (i : ℕ) : ℕ :=
  371589120000000000000000000000 +
  1857945600000000000000000000*i +
  4644864000000000000000000*i^2 +
  7741440000000000000000*i^3 +
  9676800000000000000*i^4 +
  9676800000000000*i^5 +
  8064000000000*i^6 +
  5760000000*i^7 +
  3600000*i^8 +
  2000*i^9 +
  1*i^10

def top (i : ℕ) := num i + 11147673600000000000000

theorem den_pos : 0 < den := by decide
theorem num_pos (i : ℕ) : 0 < num i := by unfold num; positivity

theorem num_eq (i : ℕ) : (num i:ℝ) / den = Wide.approx (Spline.start i/2) := by
  rw [Spline.start_eq]
  unfold num den Wide.approx
  push_cast
  ring

theorem top_eq (i : ℕ) : (top i:ℝ) / den = Wide.approx (Spline.start i/2) + 0.00000003 := by
  rw [← num_eq]
  unfold top den
  push_cast
  ring

def ceil6 (a b : ℕ) := a * 10^6 / b + 1

theorem ceil6_ok (a b : ℕ) (h : 0 < b) :
    (a:ℝ)/b ≤ (ceil6 a b:ℝ)/10^6 := by
  have t : a * 10^6 < ceil6 a b * b := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
  rw [div_le_div_iff₀ (by exact_mod_cast h) (by norm_num)]
  exact_mod_cast t.le

theorem ceil8 (a b : ℕ) (h : 0 < b) :
    (a:ℝ)^8/(b:ℝ)^8 ≤ (ceil6 (a^8) (b^8):ℝ)/10^6 := by
  rw [← Nat.cast_pow,← Nat.cast_pow]
  exact ceil6_ok _ _ (pow_pos h _)

def rate (up : Bool) : ℝ := if up then 4 else -4
def expo (up : Bool) (i : ℕ) : ℕ :=
  if up then ceil6 (top i^8) (den^8) else ceil6 (den^8) (num i^8)

theorem expo_ok (up : Bool) {i : ℕ} (h : i ≤ 111) :
    exp (rate up * Spline.start i) ≤ (expo up i:ℝ)/10^6 := by
  have c : (i:ℝ) ≤ 111 := by exact_mod_cast h
  have j := Wide.approx_exp (x := Spline.start i/2)
    (by rw [Spline.start_eq]; positivity) (by rw [Spline.start_eq]; linarith only [c])
  have D : exp (4*Spline.start i) = exp (Spline.start i/2)^8 := by
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  cases up
  · have L := pow_le_pow_left₀ (show 0 ≤ (num i:ℝ)/den by positivity)
      ((num_eq i).trans_le j.1) 8
    rw [← D,div_pow] at L
    change exp (-4*Spline.start i) ≤ (ceil6 (den^8) (num i^8):ℝ)/10^6
    rw [neg_mul,exp_neg]
    have m := inv_anti₀ (show 0 < (num i:ℝ)^8/(den:ℝ)^8 from
      div_pos (pow_pos (by exact_mod_cast num_pos i) _) (pow_pos (by exact_mod_cast den_pos) _)) L
    rw [inv_div] at m
    refine m.trans ?_
    exact ceil8 den (num i) (num_pos i)
  · change exp (4*Spline.start i) ≤ (ceil6 (top i^8) (den^8):ℝ)/10^6
    rw [D]
    have L := pow_le_pow_left₀ (exp_pos _).le (j.2.trans_eq (top_eq i).symm) 8
    rw [div_pow] at L
    refine L.trans ?_
    exact ceil8 (top i) den den_pos

end Grid

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.Grid.num_eq
#check @Shift.Grid.ceil6_ok
#check @Shift.Grid.expo_ok
#print axioms Shift.Grid.num_eq
#print axioms Shift.Grid.ceil6_ok
#print axioms Shift.Grid.expo_ok
