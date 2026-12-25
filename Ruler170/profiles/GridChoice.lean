module

public import Ruler170.Arithmetic
public import Profiles.DirectBound

/-! # Elimination of the extrema by integer arithmetic alone -/
@[expose] public section
open Finset
namespace Ruler170.FiniteBound
open Arithmetic

theorem cube {t : ℕ} (ht : 2 ≤ t) : 2*t ≤ t^3 := by
  have := Nat.mul_le_mul_right t (show 2 ≤ t^2 by nlinarith)
  simpa only [pow_succ] using this

theorem positive {t : ℕ} (ht : 2 ≤ t) : 0 < count t := by
  have ht0 : 0 < t := by omega
  have hh := cube ht
  let a (_ : Fin (t^3)) := t
  have ha : a ∈ finAntidiagonal (t^3) (t^4) := by simp [a,pow_succ]
  apply lt_of_lt_of_le _ (le_sup (s:=finAntidiagonal (t^3) (t^4))
    (f:=fun a ↦ (range (t^3-2*t+1+1)).inf' nonempty_range_add_one (lag a)) ha)
  obtain ⟨d,hd,he⟩ := exists_mem_eq_inf'
    (show (range (t^3-2*t+1+1)).Nonempty from nonempty_range_add_one) (lag a)
  rw [he]
  have h := mem_range.mp hd
  have hp : 0 < t^3-d := by omega
  simp only [lag,a,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  positivity

theorem tally_identity {t : ℕ} (ht : 2 ≤ t) : tally t = cut t := by
  have point (i : ℕ) :
      gate t (i+1) = if i < Nat.sqrt (t^7/count t) then 1 else 0 := by
    rw [gate_eq t (i+1) (by omega),mul_comm]
    have h : (i+1)^2 * count t ≤ t^7 ↔ i < Nat.sqrt (t^7/count t) := by
      rw [← Nat.le_div_iff_mul_le (positive ht),← Nat.le_sqrt']
      rfl
    simp only [h]
  unfold tally cut
  simp_rw [point]
  have hh (M N : ℕ) : (range M).filter (· < N) = range (min M N) := by
    ext x; simp
  rw [sum_boole,hh,card_range,Nat.cast_id]

theorem same_u (n : ℕ) : u n = numerator n := by
  have hp : 0 < (2:ℕ)^n := by positivity
  rw [u,numerator,tally_identity (show 2 ≤ scale n by unfold scale; omega)]

theorem same_digits (n : ℕ) : delta n = digit n := by
  rw [delta,digit,same_u,same_u]

end Ruler170.FiniteBound
#print axioms Ruler170.FiniteBound.tally_identity
