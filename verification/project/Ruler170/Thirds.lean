module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# An exact integer at one of two successive positions

A rational approximation of known precision selects a position and
an integer. This integer agrees with *every* integer encoding with
scaled error at most 5/8. All decisions use the approximation.
The two algorithms below can be run on rational inputs.
-/

@[expose] public section
namespace Ruler170.Regroup
section
variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- At the outer thirds round now. In the middle use the next scale. -/
def choose (n : ℕ) (a : K) : ℕ × ℤ :=
  let x := 2^n * a
  let k := ⌊x⌋
  if 3 * (x-k) ≤ 1 then (n,k)
  else if 2 ≤ 3 * (x-k) then (n,k+1)
  else (n+1,2*k+1)

/-- Use the next available index, with a six-bit guard. -/
def state (A : ℕ → K) : ℕ → ℕ × ℤ
  | 0 => (0,2)
  | i+1 =>
      let n := (state A i).1 + 1
      choose n (A (n+6))

theorem location (n : ℕ) (x : K) :
    (choose n x).1 = n ∨ (choose n x).1 = n+1 := by
  dsimp only [choose]
  split_ifs <;> simp

theorem lengths (A : ℕ → K) (i : ℕ) :
    (state A (i+1)).1 = (state A i).1 + 1 ∨
    (state A (i+1)).1 = (state A i).1 + 2 := by
  rw [state]
  exact location _ _

theorem positions (A : ℕ → K) (i : ℕ) :
    i ≤ (state A i).1 ∧ (state A i).1 ≤ 2*i := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    have := lengths A i
    omega
end

section
variable {a c : ℝ} {n : ℕ}

theorem thirds (n : ℕ) (a : ℝ) :
    |((choose n a).2 : ℝ) - 2^(choose n a).1 * a| ≤ 1/3 := by
  have L := Int.floor_le ((2:ℝ)^n * a)
  have U := Int.lt_floor_add_one ((2:ℝ)^n * a)
  dsimp only [choose]
  split_ifs with h k
  · exact abs_le.mpr ⟨by linarith only [h],by linarith only [L]⟩
  · simp only [Int.cast_add,Int.cast_one]
    exact abs_le.mpr ⟨by linarith only [U],by linarith only [k]⟩
  simp only [Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat,pow_succ]
  exact abs_le.mpr ⟨by linarith only [k],by linarith only [h]⟩

theorem close (ha : |a-c| < (1/2:ℝ)^(n+6)) :
    |((choose n a).2 : ℝ) - 2^(choose n a).1 * c| < 35/96 := by
  have h : (2:ℝ)^n * |a-c| < 1/64 := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left ha (by positivity))
    rw [one_div_pow,pow_add]
    field_simp
    norm_num
  have E : |(2:ℝ)^(choose n a).1*a - 2^(choose n a).1*c| < 1/32 := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(choose n a).1)]
    rcases location n a with e|e
    · rw [e]; linarith only [h]
    rw [e,pow_succ]
    linarith only [h]
  refine (abs_sub_le _ ((2:ℝ)^(choose n a).1*a) _).trans_lt ?_
  linarith only [thirds n a,E]

/-- Neither a promise about a binary boundary nor tie breaking on c is needed. -/
theorem recover (ha : |a-c| < (1/2:ℝ)^(n+6)) {b : ℤ}
    (hb : |(b:ℝ) - 2^(choose n a).1 * c| ≤ 5/8) : (choose n a).2 = b := by
  have h := abs_lt.mp (close ha)
  have e := abs_le.mp hb
  have h₁ : (choose n a).2 < b+1 := by
    have H : ((choose n a).2:ℝ) < (b:ℝ)+1 := by linarith only [h,e]
    exact_mod_cast H
  have h₂ : b < (choose n a).2 + 1 := by
    have H : (b:ℝ) < ((choose n a).2:ℝ)+1 := by linarith only [h,e]
    exact_mod_cast H
  omega
end

/-- Rational arithmetic computes the very same pair. -/
theorem choose_cast (n : ℕ) (a : ℚ) : choose n (a:ℝ) = choose n a := by
  have h : ⌊(2:ℝ)^n*(a:ℝ)⌋ = ⌊(2:ℚ)^n*a⌋ := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast Int.floor_le ((2:ℚ)^n*a)
    · exact_mod_cast Int.lt_floor_add_one ((2:ℚ)^n*a)
  dsimp only [choose]
  rw [h]
  have e₁ : (3:ℝ)*(2^n*(a:ℝ) - ⌊(2:ℚ)^n*a⌋) ≤ 1 ↔
      (3:ℚ)*(2^n*a-⌊(2:ℚ)^n*a⌋) ≤ 1 := by norm_cast
  have e₂ : (2:ℝ) ≤ 3*(2^n*(a:ℝ) - ⌊(2:ℚ)^n*a⌋) ↔
      (2:ℚ) ≤ 3*(2^n*a-⌊(2:ℚ)^n*a⌋) := by norm_cast
  simp only [e₁,e₂]

theorem state_cast (A : ℕ → ℚ) (i : ℕ) :
    state (fun j => (A j:ℝ)) i = state A i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [state,ih,choose_cast]

/- Rational inputs for the three finite illustrations. The required
   accuracies are proved in FinitePairs.lean. -/
def shortQ : ℚ := 1.56075
def midQ : ℚ := 1.5610178211032992034381358678503554035819193
def fineQ : ℚ := 1.56101782110329920343813586785035540358191931166163228482115887528477677048329747331001772086334199585

end Ruler170.Regroup

namespace Ruler170.Balanced

/-- Input is a scaled approximation, with twelve guard bits. -/
def inspect {K : Type*} [Field K] [LinearOrder K] [FloorRing K] (x : K) : Option ℤ :=
  let k := ⌊x⌋
  if 1000*(x-k) ≤ 492 then some k
  else if 560 ≤ 1000*(x-k) then some (k+1)
  else none

def readAt {K : Type*} [Field K] [LinearOrder K] [FloorRing K] (A : ℕ → K) (n : ℕ) :=
  inspect (2^n * A (n+12))

theorem inspect_cast (x : ℚ) : inspect (x:ℝ) = inspect x := by
  have E : ⌊(x:ℝ)⌋ = ⌊x⌋ := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast Int.floor_le x
    · exact_mod_cast Int.lt_floor_add_one x
  dsimp only [inspect]
  rw [E]
  have F : (1000:ℝ)*((x:ℝ)-⌊x⌋) ≤ 492 ↔ 1000*(x-⌊x⌋) ≤ 492 := by norm_cast
  have G : (560:ℝ) ≤ 1000*((x:ℝ)-⌊x⌋) ↔ 560 ≤ 1000*(x-⌊x⌋) := by norm_cast
  simp only [F,G]

theorem read_cast (A : ℕ → ℚ) (n : ℕ) :
    readAt (fun m => (A m:ℝ)) n = readAt A n := by
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,readAt] using
    inspect_cast ((2:ℚ)^n*A (n+12))

def signed (B : ℕ → Option ℤ) (n : ℕ) : Option ℤ :=
  match B n, B (n+1) with
  | some a, some b => some (b-2*a)
  | _, _ => none

end Ruler170.Balanced
#print axioms Ruler170.Regroup.recover
#print axioms Ruler170.Regroup.state_cast
