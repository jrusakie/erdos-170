module

public import Ruler170.Digits

/- From Short170/Short170/Arithmetic.lean at c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac.
   Replaced the import and the score-positivity proof. The six arithmetic
   definitions and all public statements are unchanged. -/

@[expose] public section

/-!
# An alternative formula for the terms using elementary integer arithmetic

Every test in the coefficient can be replaced by a quotient. Products
encode the two quantifiers over the finite grid. No square roots, optima,
search bounds depending on the answer, or real comparisons occur here.
-/
namespace Ruler170.Arithmetic
open Finset

def bit (T x : ℕ) := 1 / (1 + x / (T+1))

def rowBit {m : ℕ} (T k r : ℕ) (a : Fin m → ℕ) : ℕ :=
  1 - ∏ d ∈ range (k+1), (1 - bit T (lag a d * r^2))

def gate (t r : ℕ) : ℕ :=
  ∏ a ∈ finAntidiagonal (t^3) (t^4), rowBit (t^7) (t^3-2*t+1) r a

def tally (t : ℕ) := ∑ i ∈ range (3*t), gate t (i+1)

def u (n : ℕ) := (tally (scale n)+24) / 48

def delta (n : ℕ) : ℤ := (u (n+1):ℤ) - 2 * u n

theorem bit_eq (T x : ℕ) : bit T x = if x ≤ T then 1 else 0 := by
  unfold bit
  by_cases h : x ≤ T
  · rw [ite_eq_left h, Nat.div_eq_of_lt (by omega : x < T+1)]
  · have hh : 0 < x / (T+1) := Nat.div_pos (by omega) (by omega)
    rw [ite_eq_right h, Nat.div_eq_of_lt (by omega : 1 < 1+x/(T+1))]

theorem rowBit_eq {m : ℕ} (T k r : ℕ) (a : Fin m → ℕ) :
    rowBit T k r a =
      if ∃ d ∈ range (k+1), lag a d * r^2 ≤ T then 1 else 0 := by
  unfold rowBit
  split
  · rename_i h
    obtain ⟨d,hd,hd'⟩ := h
    rw [Finset.prod_eq_zero hd (by rw [bit_eq, ite_eq_left hd']; rfl), Nat.sub_zero]
  · rename_i h
    rw [Finset.prod_eq_one (fun d hd => by
      have hh : ¬ lag a d * r^2 ≤ T := fun hle => h ⟨d,hd,hle⟩
      rw [bit_eq, ite_eq_right hh, Nat.sub_zero]), Nat.sub_self]

theorem gate_eq (t r : ℕ) (hr : 0 < r) :
    gate t r = if count t * r^2 ≤ t^7 then 1 else 0 := by
  have hp : 0 < r^2 := by positivity
  unfold gate
  split
  · rename_i h
    rw [← Nat.le_div_iff_mul_le hp, count, statistic, Finset.sup_le_iff] at h
    apply Finset.prod_eq_one
    intro a ha
    obtain ⟨d,hd,hle⟩ := (Finset.inf'_le_iff _).mp (h a ha)
    rw [rowBit_eq, ite_eq_left ⟨d,hd,(Nat.le_div_iff_mul_le hp).mp hle⟩]
  · rename_i h
    rw [← Nat.le_div_iff_mul_le hp, count, statistic, Finset.sup_le_iff] at h
    obtain ⟨a,ha⟩ := not_forall.mp h
    obtain ⟨ha',hne⟩ := Classical.not_imp.mp ha
    apply Finset.prod_eq_zero ha'
    rw [rowBit_eq, ite_eq_right]
    rintro ⟨d,hd,hle⟩
    exact hne ((Finset.inf'_le_iff _).mpr ⟨d,hd,(Nat.le_div_iff_mul_le hp).mpr hle⟩)

theorem tally_eq {t : ℕ} (ht : 2 ≤ t) : tally t = cut t := by
  have hb : 0 < count t := by
    have H := (SparseRulers.IntegerSeries.coefficient_bounds ht).1
    by_contra! h
    rw [count_eq (by omega),Nat.eq_zero_of_le_zero h] at H
    simp at H
  have point (i : ℕ) :
      gate t (i+1) = if i < Nat.sqrt (t^7/count t) then 1 else 0 := by
    rw [gate_eq t (i+1) (by omega), mul_comm]
    have h : (i+1)^2 * count t ≤ t^7 ↔ i < Nat.sqrt (t^7/count t) := by
      rw [← Nat.le_div_iff_mul_le hb, ← Nat.le_sqrt']
      rfl
    simp only [h]
  unfold tally cut
  simp_rw [point]
  have hh (M N : ℕ) : (range M).filter (· < N) = range (min M N) := by
    ext x; simp
  rw [Finset.sum_boole, hh, Finset.card_range, Nat.cast_id]

theorem u_eq (n : ℕ) : u n = numerator n := by
  have hp : 0 < (2:ℕ)^n := by positivity
  rw [u,numerator,tally_eq (show 2 ≤ scale n by unfold scale; omega)]

theorem delta_eq (n : ℕ) : delta n = digit n := by
  rw [delta,digit,u_eq,u_eq]

theorem formula : value = (u 0:ℝ) + ∑' n, (delta n:ℝ)/2^(n+1) := by
  simp only [u_eq,delta_eq,value,term]

theorem certified (n : ℕ) :
    |(u 0:ℝ) + ∑ i ∈ range n, (delta i:ℝ)/2^(i+1) - value| ≤ (5/8)/2^n := by
  simp only [u_eq,delta_eq]
  exact tail n

end Ruler170.Arithmetic
