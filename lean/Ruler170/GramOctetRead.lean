module

public import Ruler170.GramOctets

/-! Recuperación del multiplicador de 576 bits a partir de la propia banda. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

/-- El único recorte que toca toda la banda se comparte entre las ocho filas. -/
def takeRow (X e : ℕ) : ℕ :=
  ((X &&& (2^(72*64)-1)) >>> (576*e)) &&& (2^(72*8)-1)

def backwards : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => backwards n (x >>> 72) + ((x &&& (2^72-1)) <<< (72*n))

def multiplier (X e : ℕ) := backwards 8 (takeRow X e)

theorem low_digit (B X : ℕ) {n k : ℕ} (h : k < n) :
    digit B (X%B^n) k = digit B X k := by
  rw [subword,subword,Nat.mod_mod_of_dvd _ (pow_dvd_pow B (show k+1 ≤ n from h))]

theorem takeRow_read {k e : ℕ} (he : e < 8) (hk : k < 8) (X : ℕ) :
    digit (2^72) (takeRow X e) k = digit (2^72) X (8*e+k) := by
  have cut (x n : ℕ) : (x &&& (2^(72*n)-1)) = x%(2^72)^n := by
    rw [Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  have drop (x : ℕ) : (x >>> (576*e)) = x/(2^72)^(8*e) := by
    rw [Nat.shiftRight_eq_div_pow,show 576*e=72*(8*e) by omega,pow_mul]
  rw [takeRow,cut,low_digit _ _ hk,drop,cut]
  rw [show ∀ x : ℕ, digit (2^72) (x/(2^72)^(8*e)) k = digit (2^72) x (8*e+k)
    from fun x ↦ by rw [digit,digit,Nat.div_div_eq_div_mul,pow_add]]
  exact low_digit _ _ (by omega)

theorem backwards_eq (n x : ℕ) :
    backwards n x = packNat (2^72) n (fun k ↦ digit (2^72) x (n-1-k)) := by
  induction n generalizing x with
  | zero => simp [backwards,packNat]
  | succ n ih =>
    rw [backwards,ih,packNat,packNat,sum_range_succ,Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,pow_mul 2 72]
    congr 1
    · refine sum_congr rfl fun k hk ↦ ?_
      have h := mem_range.mp hk
      rw [show n+1-1-k = n-1-k+1 by omega,digit_succ]
    · simp [digit]

theorem multiplier_eq {a c e : ℕ} (ha : a ≤ c) (he : e < 8) (G : ℕ → ℕ) :
    multiplier (strip G c a) e =
    packNat (2^72) 8 (fun k ↦ blockEntry (data G) a (8*c+e) k) := by
  rw [multiplier,backwards_eq,packNat,packNat]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := mem_range.mp hk
  rw [takeRow_read he (by omega : 8-1-k < 8)]
  exact congrArg (· * (2^72)^k) (strip_read ha h)

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @takeRow_read
#check @backwards_eq
#check @multiplier_eq
#print axioms takeRow_read
#print axioms backwards_eq
#print axioms multiplier_eq
