module

public import Ruler170.TapJoin

/-! Expansión por mitades de una palabra compacta a la base de las filas de Gram. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open Ruler170.Gram.Digits

def spread (q : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u%q
  | k+1, u =>
    let n := 2^k
    splice rowBase n (spread q k (u%q^n)) (spread q k (u/q^n))

theorem spread_digit {q : ℕ} (p : 0 < q) (size : q ≤ rowBase) {k i : ℕ}
    (h : i < 2^k) (u : ℕ) :
    Gram.Digits.digit rowBase (spread q k u) i = Gram.Digits.digit q u i := by
  induction k generalizing i u with
  | zero =>
    have H : u%q < rowBase := (Nat.mod_lt _ p).trans_le size
    rw [show i = 0 by simpa using h,spread,Gram.Digits.digit,Gram.Digits.digit,
      pow_zero,pow_zero,Nat.div_one,Nat.div_one,Nat.mod_eq_of_lt H]
  | succ k ih =>
    rw [pow_succ] at h
    rw [spread]
    by_cases c : i < 2^k
    · rw [low_splice _ _ _ c,ih c,at_low q u c]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt c)
    rw [high_splice (by exact zero_lt_one.trans rowBase_large),ih (by omega),at_high]

def wide (b n k u : ℕ) : SignedWord :=
  ⟨spread (2*b) k u % rowBase^n,b*ones rowBase n⟩

structure Word (b n : ℕ) (f : ℕ → ℤ) (w : SignedWord) : Prop where
  read : ∀ i < n, w.entry rowBase i = f i
  bound : ∀ i < n, |w.entry rowBase i| ≤ (b:ℤ)
  pos : ∀ i < n, Gram.Digits.digit rowBase w.pos i < 2*b
  neg : ∀ i < n, Gram.Digits.digit rowBase w.neg i = b

theorem Chunk.word {f : ℕ → ℤ} {n u b k : ℕ} (h : Chunk b f 0 n u)
    (p : 0 < b) (size : 2*b ≤ rowBase) (t : n ≤ 2^k) :
    Word b n f (wide b n k u) := by
  have P (i : ℕ) (e : i < n) :
      Gram.Digits.digit rowBase (wide b n k u).pos i = Gram.Digits.digit (2*b) u i := by
    rw [wide,at_low _ _ e,spread_digit (by omega) size (e.trans_le t)]
  have Q (i : ℕ) (e : i < n) :
      Gram.Digits.digit rowBase (wide b n k u).neg i = b :=
    digit_bias rowBase_large (by omega) e
  have R (i : ℕ) (e : i < n) : (wide b n k u).entry rowBase i = f i := by
    rw [SignedWord.entry,P i e,Q i e,h i e,zero_add,add_sub_cancel_right]
  refine ⟨R,?_,?_,Q⟩
  · intro i e
    rw [R i e]
    simpa only [zero_add] using h.size p e
  intro i e
  rw [P i e]
  exact Nat.mod_lt _ (by omega)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.spread_digit
#check @Cubic.Chunk.word
#print axioms Cubic.spread_digit
#print axioms Cubic.Chunk.word
