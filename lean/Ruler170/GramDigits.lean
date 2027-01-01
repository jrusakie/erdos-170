module

public import Ruler170.UpperSign

/-!
# Signed coefficients of packed Gram residuals

The uniqueness argument of report 2-2 works modulo a power of the
radix. Use signed subtraction before taking the residue. Bounds on the
actual coefficients are essential, independently of the digit tests.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits

def pack (B : ℤ) (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range n, f i * B^i

theorem pack_succ (B : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    pack B (n+1) f = f 0 + B * pack B n (fun i ↦ f (i+1)) := by
  unfold pack
  rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
  exact congrArg (fun z ↦ f 0 + z) (sum_congr rfl fun i _ ↦ by ring)

theorem pack_sub (B : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    pack B n (fun i ↦ f i - g i) = pack B n f - pack B n g := by
  simp only [pack,sub_mul,sum_sub_distrib]

variable {B b c : ℤ} {n : ℕ} {y r x : ℕ → ℤ}

theorem zero_of_dvd (p : 0 < B) (small : ∀ i < n, |y i| < B)
    (div : B^n ∣ pack B n y) : ∀ i < n, y i = 0 := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pack_succ] at div
    have d : B ∣ y 0 :=
      (dvd_add_left (dvd_mul_right B _)).mp ((dvd_mul_right B (B^n)).trans div)
    have z : y 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
      rw [← Nat.cast_lt (α := ℤ),Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos p]
      exact small 0 (Nat.succ_pos n)
    rw [z,zero_add,mul_dvd_mul_iff_left p.ne'] at div
    rintro (_|i) hi
    · exact z
    exact ih (y := fun j ↦ y (j+1)) (fun j hj ↦ small (j+1) (Nat.succ_lt_succ hj))
      div i (Nat.lt_of_succ_lt_succ hi)

/-- The factor 2 expresses the half-radix bound without integer division. -/
theorem read_shifted (p : 0 < B) (size : ∀ i < n, 2 * |r i + c| < B)
    (digits : ∀ i < n, 0 ≤ x i ∧ 2 * x i < B)
    (congr : pack B n x ≡ pack B n (fun i ↦ r i + c) [ZMOD B^n]) :
    ∀ i < n, r i + c = x i := by
  have sm (i : ℕ) (hi : i < n) : |r i + c - x i| < B := by
    obtain ⟨l,u⟩ := digits i hi
    have a := abs_sub (r i + c) (x i)
    rw [abs_of_nonneg l] at a
    linarith only [a,u,size i hi]
  have dvd := congr.dvd
  rw [← pack_sub] at dvd
  exact fun i hi ↦ sub_eq_zero.mp (zero_of_dvd p sm dvd i hi)

/-- L and R can be stored as natural numbers even when their difference is negative. -/
theorem congr_of_difference {L R : ℕ}
    (model : ((L : ℤ) - (R : ℤ)) ≡ pack B n y [ZMOD B^n])
    (read : pack B n x = ((L : ℤ) - (R : ℤ)) % B^n) :
    pack B n x ≡ pack B n y [ZMOD B^n] := by
  rw [read]
  exact (Int.mod_modEq _ _).trans model

/-- The diagonal is digit zero. The remaining digits correspond to j > i. -/
structure Row (B b c : ℤ) (n : ℕ) (r x : ℕ → ℤ) : Prop where
  size : ∀ i < n, 2 * |r i + c| < B
  digits : ∀ i < n, 0 ≤ x i ∧ 2 * x i < B
  congr : pack B n x ≡ pack B n (fun i ↦ r i + c) [ZMOD B^n]
  diagonal : 1416*b + 1416*c ≤ x 0
  rest : ∀ i, 0 < i → i < n → x i < 2*c

theorem Row.bounds (h : Row B b c n r x) (p : 0 < B) (hn : 0 < n) :
    1416*b + 1415*c ≤ r 0 ∧ ∀ i, 0 < i → i < n → |r i| ≤ c := by
  have e := read_shifted p h.size h.digits h.congr
  constructor
  · linarith only [e 0 hn,h.diagonal]
  intro i hi hin
  obtain ⟨l,_⟩ := h.digits i hin
  exact abs_le.mpr ⟨by linarith only [e i hin,l],by linarith only [e i hin,h.rest i hi hin]⟩

open Ruler170.Spectral

/-- Only indices d < 1416 - i.val are read. -/
def residualRow (H L : Cell → Cell → ℤ) (i : Cell) (d : ℕ) : ℤ :=
  if h : i.val + d < 1416 then
    H i ⟨i.val+d,h⟩ - product L i ⟨i.val+d,h⟩
  else 0

theorem residualRow_eq (H L : Cell → Cell → ℤ) {i j : Cell} (ij : i ≤ j) :
    residualRow H L i (j.val-i.val) = H i j - product L i j := by
  have e : i.val + (j.val-i.val) = j.val := Nat.add_sub_of_le ij
  have h : i.val + (j.val-i.val) < 1416 := e.trans_lt j.isLt
  have a : (⟨i.val+(j.val-i.val),h⟩ : Cell) = j := Fin.ext e
  rw [residualRow,dite_eq_left h,a]

end Ruler170.Gram.Digits

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

theorem UpperTest.of_rows {M : Form} {H L : Cell → Cell → ℤ} {B b c : ℤ}
    (p : 0 < B) (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ (b : ℝ))
    (rows : ∀ i : Cell, ∃ x, Row B b c (1416-i.val) (residualRow H L i) x) :
    UpperTest M := by
  have bounds (i : Cell) :
      1416*b + 1415*c ≤ residualRow H L i 0 ∧
      ∀ d, 0 < d → d < 1416-i.val → |residualRow H L i d| ≤ c := by
    obtain ⟨x,h⟩ := rows i
    exact h.bounds p (Nat.sub_pos_of_lt i.isLt)
  apply UpperTest.of_int (L := L) (c := c) e
  · intro i j ij
    have h : i.val < j.val := ij
    rw [← residualRow_eq H L ij.le]
    exact (bounds i).2 _ (Nat.sub_pos_of_lt h) (by omega)
  intro i
  rw [← residualRow_eq H L (le_refl i),Nat.sub_self]
  exact (bounds i).1

end Ruler170.Wirtinger.Trace

#check @Ruler170.Gram.Digits.zero_of_dvd
#check @Ruler170.Gram.Digits.read_shifted
#check @Ruler170.Gram.Digits.congr_of_difference
#print Ruler170.Gram.Digits.Row
#check @Ruler170.Gram.Digits.Row.bounds
#check @Ruler170.Wirtinger.Trace.UpperTest.of_rows
#print axioms Ruler170.Gram.Digits.zero_of_dvd
#print axioms Ruler170.Gram.Digits.read_shifted
#print axioms Ruler170.Gram.Digits.congr_of_difference
#print axioms Ruler170.Gram.Digits.Row.bounds
#print axioms Ruler170.Gram.Digits.residualRow_eq
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_rows
