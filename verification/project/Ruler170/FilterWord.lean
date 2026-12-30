module

public import Ruler170.JetDigits

/-! Identidades enteras para las tablas de filtros, en base de potencias o potencias divididas. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def base : ℤ := 2^4096

def word : List ℤ → ℤ
  | [] => 0
  | a::p => a + base*word p

theorem word_add (p q : List ℤ) : word (add p q) = word p + word q := by
  induction p generalizing q with
  | nil => simp [add,word]
  | cons a p ih =>
    cases q with
    | nil => rw [add,show word [] = 0 from rfl,add_zero]
    | cons b q => rw [add,word,word,word,ih]; ring

theorem word_mul (z : ℤ) (p : List ℤ) : word (mul z p) = z*word p := by
  induction p with
  | nil => simp [mul,word]
  | cons a p ih =>
    change word (z*a::mul z p) = _
    rw [word,word,ih]
    ring

theorem word_times (p q : List ℤ) : word (times p q) = base*word p*word q := by
  induction p generalizing q with
  | nil => simp [times,word]
  | cons a p ih =>
    rw [times,word_add,word_mul,ih,word,word]
    ring

theorem zero_all {p : List ℤ} (h : sumAbs p < base) (a : word p = 0)
    (x : ℝ) (i : ℕ) : eval p x = 0 ∧ val p i x = 0 := by
  induction p generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons b p ih =>
    rw [sumAbs] at h
    rw [word] at a
    have H := sumAbs_pos p
    have H₂ := abs_nonneg b
    have R : 0 < base := by unfold base; positivity
    have L : word p = 0 := by
      by_contra e
      have P := abs_pos.mpr e
      have A : 1 ≤ |word p| := by omega
      have K := mul_le_mul_of_nonneg_left A R.le
      rw [mul_one,← abs_of_pos R,← abs_mul,show base * word p = -b by omega,abs_neg,abs_of_pos R] at K
      omega
    rw [L,mul_zero,add_zero] at a
    obtain ⟨u,v⟩ := ih (by omega) L (i+1)
    rw [a,eval,val,u,v]
    simp

theorem same {p q : List ℤ} (h : sumAbs p + sumAbs q < base) (a : word p = word q)
    (x : ℝ) : eval p x = eval q x ∧ E p x = E q x := by
  have H := zero_all (p:=add p (mul (-1) q))
    ((sumAbs_add _ _).trans_lt (by simpa [sumAbs_mul] using h))
    (by rw [word_add,word_mul,a];ring) x 0
  rw [eval_add,eval_mul,val_add,val_mul] at H
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at H
  exact H

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.same
#print axioms Ruler170.FinitePoly.same
