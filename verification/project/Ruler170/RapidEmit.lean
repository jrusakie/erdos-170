module

public import Ruler170.RapidOnce
public import Ruler170.RapidPortableProof

/-!
# The integer tape and the light verifier

Passing the integers directly avoids imposing any serialization convention
on the correctness proof of the proposer. They can be used with the same
reader as the decimal input, after the latter has been parsed.
-/

@[expose] public section
open Real
namespace Ruler170.Rapid.Construct
open Exact

def emitRows : Sheet → List ℤ → List ℤ
  | [],r => r
  | (j,p)::u,r => j :: (p.length:ℤ) :: (p ++ emitRows u r)

def emitSheet (u : Sheet) (r : List ℤ) := (u.length:ℤ) :: emitRows u r

theorem readRows (u : Sheet) (r : List ℤ) :
    Codec.rows u.length (emitRows u r) = some (u,r) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨j,p⟩
    have h : ¬ ((p.length:ℤ) < 0 ∨ (p ++ emitRows u r).length < (p.length:ℤ).toNat) := by
      rw [List.length_append]
      omega
    rw [List.length_cons,emitRows,Codec.rows,ite_eq_right h]
    simp only [Int.toNat_natCast,List.drop_left,List.take_left,ih]
    rfl

theorem readSheet (u : Sheet) (r : List ℤ) :
    Codec.readSheet (emitSheet u r) = some (u,r) := by
  rw [emitSheet,Codec.readSheet,ite_eq_right (by omega : ¬ (u.length:ℤ) < 0),
    Int.toNat_natCast,readRows]

def TrialData.tape (T : TrialData) : List ℤ :=
  let m := T.order
  let M := T.den
  (width m M:ℤ) :: (m:ℤ) :: (M:ℤ) :: knot m M T.s :: scaled M T.u :: (depth m:ℤ) ::
    emitSheet (sheet m M T.g) (emitSheet (sheet m M T.q) [])

theorem TrialData.read_tape (T : TrialData) : Codec.read T.tape = some T.built := by
  have B {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl
  have h : ¬ ((width T.order T.den:ℤ) ≤ 0 ∨ (T.order:ℤ) < 0 ∨ (T.den:ℤ) ≤ 0 ∨
      (depth T.order:ℤ) < 0) := by
    have g := T.width_ok
    have p := T.den_pos
    omega
  rw [T.built_eq,tape]
  rw [Codec.read,ite_eq_right h,readSheet]
  simp only [B,readSheet,Int.toNat_natCast]
  rfl

def tape (n : ℕ) := (once n).tape

theorem read_proposal (n : ℕ) : Codec.read (tape n) = some (proposal n) := by
  rw [tape,once_eq]
  exact (trials n).read_tape

def checkTape (n : ℕ) (l : List ℤ) : Option ℚ :=
  (Portable.Codec.read l).bind (Portable.verify n)

theorem check_eq (n : ℕ) (l : List ℤ) :
    checkTape n l = (Codec.read l).bind (verify n) := by
  rw [checkTape,← Portable.Codec.read_up]
  cases Portable.Codec.read l with
  | none => rfl
  | some p => exact Portable.verify_up n p

theorem check_sound {n : ℕ} {l : List ℤ} {y : ℚ} (h : checkTape n l = some y) :
    |(y:ℝ) - Short.answer| < (1/2:ℝ)^n := by
  rw [check_eq] at h
  obtain ⟨p,_,H⟩ := Option.bind_eq_some_iff.mp h
  exact verify_error H

theorem check_complete (n : ℕ) : checkTape n (tape n) = some (approximation n) := by
  rw [check_eq,read_proposal]
  exact (accepted n).2.1

def calculate (n : ℕ) : ℚ :=
  if n ≤ 247 then amount else Offer.dyadic n (once n).built.massQ

theorem calculate_error (n : ℕ) :
    |(calculate n:ℝ) - Short.answer| < (1/2:ℝ)^n := by
  rw [calculate]
  split
  · exact amount_bits ‹n ≤ 247›
  rw [once_eq]
  exact (accepted n).2.2

theorem value_iff_error (c : ℝ) :
    Stationary.Value c ↔ ∀ n, |(calculate n:ℝ) - c| < (1/2:ℝ)^n := by
  rw [Short.value_iff]
  constructor
  · rintro rfl
    exact calculate_error
  intro H
  by_contra e
  have p := abs_pos.mpr (sub_ne_zero.mpr e)
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (half_pos p) (by norm_num : (1/2:ℝ) < 1)
  have t := H n
  rw [abs_sub_comm] at t
  linarith only [h,t,calculate_error n,abs_sub_le c (calculate n:ℝ) Short.answer]

end Ruler170.Rapid.Construct
open Ruler170.Rapid.Construct
#check @read_proposal
#check @check_sound
#check @check_complete
#check @calculate_error
#check @value_iff_error
#print axioms tape
#print axioms checkTape
#print axioms calculate
#print axioms check_sound
#print axioms check_complete
#print axioms calculate_error
#print axioms value_iff_error
