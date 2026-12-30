module

public import Ruler170.GramWindow

/-! Bandas de ocho columnas con origen en el primer índice almacenado. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

/-- El orden se invierte sólo dentro de cada octeto. Las entradas omitidas
    son ceros del factor entero, de modo que U allí tiene el sesgo completo. -/
def data (G : ℕ → ℕ) (r k : ℕ) : ℕ :=
  if 8*(k/8) ≤ r then
    digit (2^72) (G (k/8)) (8*(r-8*(k/8))+(7-k%8))
  else 2^28

def Valid (G : ℕ → ℕ) : Prop :=
  ∀ a < 177, (G a &&& mask (2^72) (8*(1416-8*a)) 29) = G a

def strip (G : ℕ → ℕ) (c a : ℕ) : ℕ :=
  G a >>> (4608*(c-a))

variable {G : ℕ → ℕ} {a c k r : ℕ}

theorem Valid.size (h : Valid G) : ∀ i < 1416, ∀ j < 1416, data G i j < 2^29 := by
  intro i hi j hj
  unfold data
  split
  · have H := h (j/8) (by omega)
    exact (masked_bound (by decide) (by decide) H).2 _ (by omega)
  decide

theorem tail (G : ℕ → ℕ) (i j : Cell) (hj : 8*(i.val/8+1) ≤ j.val) :
    factor (data G) i j = 0 := by
  rw [factor,data,ite_eq_right (by omega : ¬8*(j.val/8) ≤ i.val)]
  norm_num

theorem strip_read (ha : a ≤ c) (hk : k < 8) :
    digit (2^72) (strip G c a) (8*r+(7-k)) =
      blockEntry (data G) a (8*c+r) k := by
  have E : 4608*(c-a) = 72*(8*(8*c-8*a)) := by omega
  rw [strip,Nat.shiftRight_eq_div_pow,E,pow_mul 2 72,digit,Nat.div_div_eq_div_mul,
    ← pow_add,blockEntry,data,show (8*a+k)/8 = a by omega,show (8*a+k)%8 = k by omega,
    ite_eq_left (by omega : 8*a ≤ 8*c+r),digit]
  rw [show 8*(8*c-8*a)+(8*r+(7-k)) = 8*(8*c+r-8*a)+(7-k) by omega]

theorem Valid.strip_lt (h : Valid G) (ha : a ≤ c) (hc : c < 177) :
    strip G c a < (2^72)^(8*(1416-8*c)) := by
  have H := (masked_bound (by decide) (by decide) (h a (by omega))).1
  rw [strip,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),
    show 4608*(c-a) = 72*(8*(8*c-8*a)) by omega,pow_mul 2 72,← pow_add,
    show 8*(1416-8*c)+8*(8*c-8*a) = 8*(1416-8*a) by omega]
  exact H

theorem Valid.strip_pack (h : Valid G) (ha : a ≤ c) (hc : c < 177) :
    strip G c a = packNat (2^72) (8*(1416-8*c))
      (reverseBlock 8 (fun r k ↦ blockEntry (data G) a (8*c+r) k)) := by
  calc
    _ = packNat (2^72) (8*(1416-8*c)) (digit (2^72) (strip G c a)) := by
      rw [recover,Nat.mod_eq_of_lt (h.strip_lt ha hc)]
    _ = _ := by
      unfold packNat
      refine sum_congr rfl fun d _ ↦ ?_
      have E := strip_read (G := G) (r := d/8) (k := 7-d%8) ha (by omega)
      rw [show 8*(d/8)+(7-(7-d%8))=d by omega] at E
      rw [E,reverseBlock]

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Valid.size
#check @tail
#check @Valid.strip_pack
#print axioms Valid.size
#print axioms tail
#print axioms strip_read
#print axioms Valid.strip_pack
