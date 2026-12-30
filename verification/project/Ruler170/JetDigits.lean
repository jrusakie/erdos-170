module

public import Ruler170.JetError

/-!
# Certifying polynomial products by signed Kronecker substitution
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def radix : ℤ := 2^1344

def pack : List ℤ → ℤ
  | [] => 0
  | a::p => a + radix * pack p

def sumAbs : List ℤ → ℤ
  | [] => 0
  | a::p => |a| + sumAbs p

theorem sumAbs_pos (p : List ℤ) : 0 ≤ sumAbs p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [sumAbs]; exact add_nonneg (abs_nonneg _) ih

theorem pack_add (p q : List ℤ) : pack (add p q) = pack p + pack q := by
  induction p generalizing q with
  | nil => rw [add,pack,zero_add]
  | cons a p ih =>
    cases q with
    | nil => rw [add,show pack [] = 0 from rfl,add_zero]
    | cons b q => rw [add,pack,pack,pack,ih]; ring

theorem sumAbs_add (p q : List ℤ) : sumAbs (add p q) ≤ sumAbs p + sumAbs q := by
  induction p generalizing q with
  | nil => rw [add,sumAbs,zero_add]
  | cons a p ih =>
    cases q with
    | nil => rw [add,show sumAbs [] = 0 from rfl,add_zero]
    | cons b q =>
      rw [add,sumAbs,sumAbs,sumAbs,add_add_add_comm |a|]
      exact add_le_add (abs_add_le a b) (ih q)

theorem pack_mul (a : ℤ) (p : List ℤ) : pack (mul a p) = a * pack p := by
  induction p with
  | nil => simp [mul,pack]
  | cons b p ih =>
    change pack (a*b::mul a p) = _
    rw [pack,pack,ih]
    ring

theorem sumAbs_mul (a : ℤ) (p : List ℤ) : sumAbs (mul a p) = |a| * sumAbs p := by
  induction p with
  | nil => simp [mul,sumAbs]
  | cons b p ih =>
    change sumAbs (a*b::mul a p) = _
    rw [sumAbs,sumAbs,ih,abs_mul,mul_add]

theorem pack_times (p q : List ℤ) : pack (times p q) = radix * pack p * pack q := by
  induction p generalizing q with
  | nil => simp [times,pack]
  | cons a p ih =>
    rw [times,pack_add,pack_mul,ih,pack,pack]
    ring

theorem sumAbs_times (p q : List ℤ) : sumAbs (times p q) ≤ sumAbs p * sumAbs q := by
  induction p generalizing q with
  | nil => simp [times,sumAbs]
  | cons a p ih =>
    rw [times]
    apply (sumAbs_add _ _).trans
    apply (add_le_add le_rfl (ih _)).trans
    rw [sumAbs_mul,sumAbs,sumAbs,abs_zero,zero_add,add_mul]

theorem pack_zero (p : List ℤ) (h : sumAbs p < radix) (a : pack p = 0) (i : ℕ) (x : ℝ) :
    val p i x = 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons b p ih =>
    rw [sumAbs] at h
    rw [pack] at a
    have H := sumAbs_pos p
    have H₂ := abs_nonneg b
    have R : 0 < radix := by omega
    have L : pack p = 0 := by
      by_contra e
      have P := abs_pos.mpr e
      have A : 1 ≤ |pack p| := by omega
      have K := mul_le_mul_of_nonneg_left A R.le
      rw [mul_one,← abs_of_pos R,← abs_mul,show radix * pack p = -b by omega,abs_neg,abs_of_pos R] at K
      omega
    rw [L,mul_zero,add_zero] at a
    rw [val,a,ih (by omega) L]
    simp

end

end Ruler170.Jets
#print axioms Ruler170.Jets.pack_zero
