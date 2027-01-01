module

public import Ruler170.Rows

/-!
# Reading natural numbers in radix 2 to the power 96

The use of wide digits for exact products follows Nicolas Fernando Martini.
The row actions here use Toeplitz and Hankel products of different lengths.
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

def R : ℕ := 2^96
def digit (x i : ℕ) := x / R^i % R
def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * R^i

theorem large : 1 < R := by decide +kernel
theorem pos : 0 < R := lt_trans Nat.zero_lt_one large
theorem less (x i : ℕ) : digit x i < R := Nat.mod_lt _ pos

theorem subword (x i : ℕ) : digit x i = x % R^(i+1) / R^i := by
  rw [digit,pow_succ,Nat.mod_mul_right_div_self]

theorem low {n i : ℕ} (a : i < n) (x : ℕ) :
    digit (x % R^n) i = digit x i := by
  rw [subword,subword,Nat.mod_mod_of_dvd _ (pow_dvd_pow R (show i+1 ≤ n from a))]

theorem high (x j i : ℕ) : digit (x / R^j) i = digit x (j+i) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_add]

theorem zero {x n i : ℕ} (a : x < R^n) (h : n ≤ i) : digit x i = 0 := by
  rw [digit,Nat.div_eq_of_lt (a.trans_le (Nat.pow_le_pow_right pos h)),Nat.zero_mod]

theorem pack_next (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = pack n f + f n * R^n := sum_range_succ _ _

theorem recover (x n : ℕ) : pack n (digit x) = x % R^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack_next,ih,subword,mul_comm]
    have e := Nat.mod_add_div (x % R^(n+1)) (R^n)
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow R (Nat.le_succ n))] at e

theorem exact_pack {x n : ℕ} (a : x < R^n) : pack n (digit x) = x := by
  rw [recover,Nat.mod_eq_of_lt a]

theorem bound {n : ℕ} {f : ℕ → ℕ} (a : ∀ i < n, f i < R) : pack n f < R^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun i hi ↦ a i (by omega))
    have p := Nat.mul_le_mul_right (R^n) (show f n + 1 ≤ R from a n (by omega))
    rw [add_mul,one_mul,mul_comm R] at p
    rw [pack_next,pow_succ]
    omega

theorem take {n i : ℕ} {f : ℕ → ℕ} (a : ∀ j < n, f j < R) (h : i < n) :
    digit (pack n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have c := bound (n:=n) (f:=f) (fun j hj ↦ a j (by omega))
    rw [pack_next,mul_comm (f n)]
    rcases (show i < n ∨ i = n by omega) with e|rfl
    · rw [← low e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c]
      exact ih (fun j hj ↦ a j (by omega)) e
    rw [digit,Nat.add_mul_div_left _ _ (pow_pos pos _),Nat.div_eq_of_lt c,zero_add]
    exact Nat.mod_eq_of_lt (a _ h)

end Ruler170.Lanes
#print axioms Ruler170.Lanes.take
