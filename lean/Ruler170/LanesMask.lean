module

public import Ruler170.LanesDigits

/-!
# Bounds for all digits from one mask
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

def ones (n : ℕ) := (R^n-1)/(R-1)
def mask (n t : ℕ) := (2^t-1)*ones n
def ok (n t z : ℕ) := Nat.beq (z &&& mask n t) z

theorem ones_eq (n : ℕ) : ones n = pack n (fun _ ↦ 1) := by
  have E : pack n (fun _ ↦ 1) * (R-1) + 1 = R^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_next,one_mul,add_mul,pow_succ]
      have a : R^n*(R-1)+R^n = R^n*R := by
        rw [← mul_add_one,Nat.sub_add_cancel large.le]
      omega
  rw [ones,← E,Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt large)]

theorem multiple (n k : ℕ) (f : ℕ → ℕ) :
    k * pack n f = pack n (fun i ↦ k * f i) := by
  simp only [pack,mul_sum,mul_assoc]

theorem spread (n k : ℕ) : k*ones n = pack n (fun _ ↦ k) := by
  simp only [ones_eq,multiple,mul_one]

theorem masking (x y i : ℕ) :
    digit (x &&& y) i = (digit x i &&& digit y i) := by
  simp only [digit,R,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem checked {x n t : ℕ} (a : ok n t x = true) (b : 2^t ≤ R) :
    x < R^n ∧ ∀ i < n, digit x i < 2^t := by
  have H := Nat.eq_of_beq_eq_true a
  have p : 0 < (2:ℕ)^t := pow_pos (by decide) _
  have K : 2^t-1 < R := by omega
  have E : mask n t = pack n (fun _ ↦ 2^t-1) := spread n _
  constructor
  · have j := Nat.and_le_right (n:=x) (m:=mask n t)
    rw [H,E] at j
    exact j.trans_lt (bound (fun _ _ ↦ K))
  intro i hi
  have j := Nat.and_le_right (n:=digit x i) (m:=digit (mask n t) i)
  rw [← masking,H,E,take (fun _ _ ↦ K) hi] at j
  omega

end Ruler170.Lanes
#print axioms Ruler170.Lanes.checked
