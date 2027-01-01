module

public import Ruler170.ReadAll

/-!
# An individual test with a shrinking interval of uncertainty

For later terms the input is one rational approximation to the mass
at precision 2n. Multiplying the error by 2^n still leaves room to
distinguish the old numerator except near half integers.
-/

@[expose] public section
open SparseRulers.Reference

namespace Ruler170.Bands

def test {K : Type*} [Field K] [LinearOrder K] [FloorRing K] (n : ℕ) (x : K) :
    Option ℤ :=
  let k := ⌊x⌋
  if x-k+16777217/2^n ≤ 1/2 then some k
  else if 1/2+16777217/2^n ≤ x-k then some (k+1)
  else none

def read {K : Type*} [Field K] [LinearOrder K] [FloorRing K] (A : ℕ → K) (n : ℕ) :=
  if n ≤ 331 then some (old n:ℤ) else test n (2^n*A (n+n))

theorem test_cast (n : ℕ) (x : ℚ) : test n (x:ℝ) = test n x := by
  have E : ⌊(x:ℝ)⌋ = ⌊x⌋ := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast Int.floor_le x
    · exact_mod_cast Int.lt_floor_add_one x
  dsimp only [test]
  rw [E]
  have F : (x:ℝ)-⌊x⌋+16777217/2^n ≤ 1/2 ↔ x-⌊x⌋+16777217/2^n ≤ 1/2 := by
    conv_rhs => rw [← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_one]
  have G : 1/2+16777217/2^n ≤ (x:ℝ)-⌊x⌋ ↔ 1/2+16777217/2^n ≤ x-⌊x⌋ := by
    conv_rhs => rw [← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_one]
  simp only [F,G]

theorem read_cast (A : ℕ → ℚ) (n : ℕ) :
    read (fun m => (A m:ℝ)) n = read A n := by
  unfold read
  split
  · rfl
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using test_cast n ((2:ℚ)^n*A (n+n))

noncomputable section

theorem scaled {a : ℝ} {n : ℕ} (h : |a-rulerConstant| < (1/2:ℝ)^(n+n)) :
    |(2:ℝ)^n * a - 2^n * rulerConstant| < 1 / 2^n := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (by positivity))
  rw [one_div_pow,pow_add]
  field_simp

theorem tested (E : Envelope) {x : ℝ} {n : ℕ} {u : ℤ}
    (h : |x - 2^n*rulerConstant| < 1/2^n) (hu : test n x = some u) :
    u = (Arithmetic.u n:ℤ) := by
  have L := Int.floor_le x
  have H := Int.lt_floor_add_one x
  obtain ⟨hl,hh⟩ := abs_lt.mp h
  obtain ⟨a,b⟩ := E n
  have U : (Arithmetic.u n:ℝ)-x < 1/2+16777217/2^n := by
    have e : (1:ℝ)/(128*2^n)+1/2^n ≤ 16777217/2^n := by field_simp; norm_num
    linarith only [a,hl,e]
  have V : x-Arithmetic.u n < 1/2+16777217/2^n := by
    have e : (2:ℝ)^24/2^n+1/2^n = 16777217/2^n := by field_simp; norm_num
    linarith only [b,hh,e,min_le_right (3/50:ℝ) (2^24/2^n)]
  dsimp only [test] at hu
  split_ifs at hu with i j
  · have K : (⌊x⌋:ℝ) < Arithmetic.u n + 1 ∧
        (Arithmetic.u n:ℝ) < (⌊x⌋:ℝ)+1 :=
      ⟨by linarith only [V,L,i],by linarith only [U,i]⟩
    have B : ⌊x⌋ < (Arithmetic.u n:ℤ)+1 ∧ (Arithmetic.u n:ℤ) < ⌊x⌋+1 := by exact_mod_cast K
    rw [Option.some.inj hu] at B
    omega
  · have K : (⌊x⌋:ℝ)+1 < Arithmetic.u n + 1 ∧
        (Arithmetic.u n:ℝ) < (⌊x⌋:ℝ)+1+1 :=
      ⟨by linarith only [V,j],by linarith only [U,H,j]⟩
    have B : ⌊x⌋+1 < (Arithmetic.u n:ℤ)+1 ∧ (Arithmetic.u n:ℤ) < ⌊x⌋+1+1 := by
      exact_mod_cast K
    rw [Option.some.inj hu] at B
    omega

theorem near {x : ℝ} {n : ℕ}
    (h : |x - 2^n*rulerConstant| < 1/2^n) (hu : test n x = none) :
    |(2:ℝ)^n*rulerConstant - (⌊x⌋ + 1/2:ℝ)| < 2^25/2^n := by
  obtain ⟨hl,hh⟩ := abs_lt.mp h
  have e : (16777217:ℝ)/2^n + 1/2^n ≤ 2^25/2^n := by field_simp; norm_num
  dsimp only [test] at hu
  split_ifs at hu with i j
  apply abs_lt.mpr
  constructor <;> linarith only [hl,hh,i,j,e]

theorem known (E : Envelope) (p : Stationary.Places rulerConstant)
    {A : ℕ → ℝ} (h : ∀ n, |A n-rulerConstant| < (1/2:ℝ)^n)
    (n : ℕ) (k : ℤ) (e : read A n = some k) :
    k = (Arithmetic.u n:ℤ) := by
  unfold read at e
  split at e
  · rename_i hn
    rw [(all_terms E p).1 n hn]
    exact (Option.some.inj e).symm
  exact tested E (scaled (h (n+n))) e

theorem unknown {A : ℕ → ℝ} (h : ∀ n, |A n-rulerConstant| < (1/2:ℝ)^n)
    {n : ℕ} (e : read A n = none) :
    332 ≤ n ∧ ∃ k : ℤ, |(2:ℝ)^n*rulerConstant - (k + 1/2:ℝ)| < 2^25/2^n := by
  unfold read at e
  split at e
  · contradiction
  exact ⟨by omega,_,near (scaled (h (n+n))) e⟩

end
end Ruler170.Bands

#print axioms Ruler170.Bands.read_cast
#print axioms Ruler170.Bands.known
#print axioms Ruler170.Bands.unknown
