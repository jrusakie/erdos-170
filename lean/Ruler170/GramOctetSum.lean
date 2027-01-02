module

public import Ruler170.GramOctetRead

/-! Un recorte por cada banda activa y una extracción para toda la fila. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def pick (n e Z : ℕ) : ℕ :=
  (Z >>> (576*e+504)) &&& mask rowBase n 72

theorem pick_eq (n e Z : ℕ) :
    pick n e Z = extractRow 72 8 n (Z/(2^576)^e) := by
  have E : (2:ℕ)^(576*e+504) = (2^576)^e*(2^72)^(8-1) := by
    rw [pow_add,pow_mul 2 576,← pow_mul 2 72]
  have F : ((2:ℕ)^72)^8 = rowBase := by
    rw [← pow_mul,show 72*8 = (576:ℕ) by decide,rowBase]
  rw [pick,Nat.shiftRight_eq_div_pow,E,extractRow,Nat.div_div_eq_div_mul,F]

def sums (G : ℕ → ℕ) (c e n : ℕ) :=
  pick n e (ones (2^72) 8 * total (strip G c) (c+1))

def dots (G : ℕ → ℕ) (c e n : ℕ) :=
  pick n e (total (fun a ↦ multiplier (strip G c a) e * strip G c a) (c+1))

variable {G : ℕ → ℕ} {c e : ℕ} {i : Cell}

theorem Valid.pick (h : Valid G) (hi : 8*c+e = i.val)
    {F : ℕ → ℕ → ℕ} (hf : ∀ a < c+1, ∀ k < 8, F a k < 2^29)
    {f : ℕ → ℕ} (hw : ∀ a < c+1, f a = packNat (2^72) 8 (F a)) :
    Octets.pick (1416-i.val) e (total (fun a ↦ f a * strip G c a) (c+1)) =
      suffixRow (data G) (c+1) i F := by
  have hc : c < 177 := by omega
  let V := fun a r k ↦ blockEntry (data G) a (8*c+r) k
  have hv : ∀ a < c+1, ∀ r < 1416-8*c, ∀ k < 8, V a r k < 2^29 := by
    intro a ha r hr k hk
    exact h.size (8*c+r) (by omega) (8*a+k) (by omega)
  have E : total (fun a ↦ f a * strip G c a) (c+1) =
      accumulate (2^72) (c+1) 8 (8*(1416-8*c)) F (fun a ↦ reverseBlock 8 (V a)) := by
    rw [total_eq,accumulate]
    refine sum_congr rfl fun a ha ↦ ?_
    have A := mem_range.mp ha
    rw [hw a A,h.strip_pack (by omega) hc]
  rw [pick_eq,E,extract_inner8_from (by omega) hf hv (by omega : e+(1416-i.val) ≤ 1416-8*c),
    suffixRow_eq h.size (by omega) i hf]
  simp only [V,← add_assoc,hi]

theorem Valid.sums_eq (h : Valid G) (hi : 8*c+e = i.val) :
    sums G c e (1416-i.val) = sumsRow (data G) (c+1) i := by
  have E : ones (2^72) 8 * total (strip G c) (c+1) =
      total (fun a ↦ ones (2^72) 8 * strip G c a) (c+1) := by
    rw [total_eq,total_eq,mul_sum]
  rw [sums,E]
  exact h.pick hi (fun _ _ _ _ ↦ by decide) (fun _ _ ↦ ones_eq (by decide) 8)

theorem Valid.dots_eq (h : Valid G) (hi : 8*c+e = i.val) (he : e < 8) :
    dots G c e (1416-i.val) = dotRow (data G) (c+1) i := by
  apply h.pick hi
  · intro a ha k hk
    exact h.size i.val i.isLt (8*a+k) (by omega)
  intro a ha
  rw [multiplier_eq (by omega) he,hi]

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Valid.pick
#check @Valid.sums_eq
#check @Valid.dots_eq
#print axioms Valid.pick
#print axioms Valid.sums_eq
#print axioms Valid.dots_eq
