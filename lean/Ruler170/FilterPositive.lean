module

public import Ruler170.FilterCompose
public import Ruler170.GramMask

/-! Test simultáneo del signo de los coeficientes sin desempaquetar la palabra. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Ruler170.Gram.Digits

def nonnegative (a : Code) (n : ℕ) :=
  decide (0 ≤ a.num ∧ 2*a.cap < base ∧
    (a.num.toNat &&& mask (2^4096) n 4095) = a.num.toNat)

private theorem extract_left {x y a b B : ℤ} (w : a+B*x = b+B*y) (q : 2*|a| < B)
    (r : 2*|b| < B) : a = b ∧ x = y := by
  have E : x = y := by
    by_contra e
    have R := abs_nonneg a
    have U := abs_pos.mpr (sub_ne_zero.mpr e)
    have H := mul_le_mul_of_nonneg_left (show 1 ≤ |x-y| by omega) (by omega : 0 ≤ B)
    rw [mul_one,← abs_of_nonneg (by omega : 0 ≤ B),← abs_mul,mul_sub,
      show B*x-B*y=b-a by linarith only [w],abs_of_nonneg (by omega : 0 ≤ B)] at H
    have V := abs_sub b a
    omega
  exact ⟨by rw [E] at w;exact add_right_cancel w,E⟩

private theorem signed_eval {p : List ℤ} {N : ℕ} (a : 2*sumAbs p < base)
    (b : word p = N) (d : ∀ i, Gram.Digits.digit (2^4096) N i < 2^4095)
    {t : ℝ} (h : 0 ≤ t) : 0 ≤ eval p t := by
  induction p generalizing N with
  | nil => exact le_rfl
  | cons x p ih =>
    rw [word] at b
    rw [sumAbs] at a
    have X := sumAbs_pos p
    have Y := abs_nonneg x
    have K := d 0
    rw [Gram.Digits.digit,pow_zero,Nat.div_one] at K
    have V : 2*|(↑(N % 2^4096 : ℕ):ℤ)| < base := by
      rw [abs_of_nonneg (by positivity)]
      have L : (2:ℕ)*2^4095 = 2^4096 := by rw [← pow_succ']
      unfold base
      exact_mod_cast (Nat.mul_lt_mul_of_pos_left K (by decide : 0 < 2)).trans_eq L
    have Q : x+base*word p = (↑(N % 2^4096 : ℕ):ℤ)+base*↑(N / 2^4096 : ℕ) := by
      rw [b]
      have T := congrArg (fun z : ℕ ↦ (z:ℤ)) (Nat.mod_add_div N (2^4096)).symm
      simpa only [base,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using T
    obtain ⟨D,E⟩ := extract_left Q (by omega) V
    have Z (i : ℕ) : Gram.Digits.digit (2^4096) (N / 2^4096) i < 2^4095 := by
      rw [← digit_succ];exact d _
    rw [eval,D]
    exact add_nonneg (by positivity) (mul_nonneg h (ih (by omega) E Z))

theorem Rep.nonneg {x y : ℝ} {a : Code} {n : ℕ} (h : Rep x a y)
    (p : nonnegative a n = true) (q : 0 ≤ x) : 0 ≤ y := by
  obtain ⟨b,w,s,rfl⟩ := h
  obtain ⟨v,u,d⟩ := of_decide_eq_true p
  have L : 1 < (2:ℕ)^4096 := one_lt_pow₀ (by decide) (by decide)
  have F (i j : ℕ) (e : i ≤ j) : (2:ℕ)^i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) e
  obtain ⟨J,M⟩ := masked_bound (w:=4096) (t:=4095) (m:=n) L (F 4095 4096 (by decide)) d
  apply signed_eval (N:=a.num.toNat) (by omega) (by rw [w,Int.toNat_of_nonneg v]) _ q
  intro i
  rcases lt_or_ge i n with e|e
  · exact M i e
  rw [Gram.Digits.digit,Nat.div_eq_of_lt (J.trans_le (Nat.pow_le_pow_right (by exact zero_lt_one.trans L) e)),Nat.zero_mod]
  positivity

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.nonnegative
#check @Ruler170.FinitePoly.Rep.nonneg
#print axioms Ruler170.FinitePoly.Rep.nonneg
